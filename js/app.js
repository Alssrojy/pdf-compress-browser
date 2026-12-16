// UI controller + job orchestration. All work happens on this device:
// Web Workers run the PDF engine, the browser renders pages with pdf.js,
// and IndexedDB keeps a copy so a cancelled/interrupted job can resume.
import * as pdfjsLib from '../vendor/pdfjs/pdf.min.mjs';
import * as core from './core.js';
import * as store from './store.js';

pdfjsLib.GlobalWorkerOptions.workerSrc = new URL('../vendor/pdfjs/pdf.worker.min.mjs', import.meta.url).href;
const PDFJS_BASE = new URL('../vendor/pdfjs/', import.meta.url).href;
const PDFJS_OPTS = {
  cMapUrl: PDFJS_BASE + 'cmaps/',
  cMapPacked: true,
  standardFontDataUrl: PDFJS_BASE + 'standard_fonts/',
  wasmUrl: PDFJS_BASE + 'wasm/',
  iccUrl: PDFJS_BASE + 'iccs/',
  isEvalSupported: false,
  useSystemFonts: false,
};

const MAX_BYTES = 500 * 1024 * 1024;
const MAX_PAGES = 2000;
const TTL = 24 * 3600 * 1000;
const TARGET_UNITS = 24;
const QUALITY_LABELS = ['أعلى دقة', 'دقة عالية', 'متوازنة', 'أصغر حجم'];

let S = null;              // session state
let fileObj = null;        // picked File (this page load)
let pdfProxy = null;       // pdf.js document (source) for crop/render
let pdfProxyTask = null;   // its loading task (owns the worker)
let pdfProxyKey = null;
let outUrl = null;
let outName = '';
let outBlob = null;
let shareUrl = null;   // hosted link for sharing via Telegram/WhatsApp (no download)
let pool = null;
let memUnits = new Map();  // fallback store when IndexedDB quota fails
let pilotMemo = new Map(); // ckey -> size
let cropMemo = null;       // {sig, boxes}

let formAnswer = null;
let background = false;
let formOverride = false;
let formRenderKey = null;
let dropErrMsg = '';
let formError = '';
let banner = null;

let running = false;
let cancelRequested = false;
let lastSave = 0;
let saveTimer = null;

// ------------------------------------------------------------------ DOM utils
function $(id) { return document.getElementById(id); }
function show(id, on) { const e = typeof id === 'string' ? $(id) : id; if (e) e.classList.toggle('hide', !on); }

function fmtMB(bytes) {
  const mb = (Number(bytes) || 0) / 1048576;
  if (mb >= 100) return String(Math.round(mb));
  if (mb >= 10) return mb.toFixed(1).replace(/\.0$/, '');
  return mb.toFixed(2).replace(/0+$/, '').replace(/\.$/, '');
}
function fmtGoal(v) { const n = Number(v) || 0; return String(Math.round(n * 100) / 100) + ' ميجا'; }
function fmtDur(s) {
  s = Math.max(0, Math.round(Number(s) || 0));
  if (s < 60) return s + ' ثانية';
  const m = Math.floor(s / 60), r = s % 60;
  if (m < 60) return r ? (m + ' دقيقة و' + r + ' ثانية') : (m + ' دقيقة');
  const h = Math.floor(m / 60);
  return h + ' ساعة و' + (m % 60) + ' دقيقة';
}
function sleep(ms) { return new Promise((r) => setTimeout(r, ms)); }
function uid() {
  try {
    const a = new Uint8Array(16);
    crypto.getRandomValues(a);
    return Array.from(a, (b) => b.toString(16).padStart(2, '0')).join('');
  } catch (e) {
    return (Date.now().toString(16) + Math.random().toString(16).slice(2)).padEnd(32, '0').slice(0, 32);
  }
}
function hashStr(s) {
  let h1 = 0xdeadbeef ^ s.length, h2 = 0x41c6ce57 ^ s.length;
  for (let i = 0; i < s.length; i++) {
    const ch = s.charCodeAt(i);
    h1 = Math.imul(h1 ^ ch, 2654435761);
    h2 = Math.imul(h2 ^ ch, 1597334677);
  }
  h1 = Math.imul(h1 ^ (h1 >>> 16), 2246822507) ^ Math.imul(h2 ^ (h2 >>> 13), 3266489909);
  h2 = Math.imul(h2 ^ (h2 >>> 16), 2246822507) ^ Math.imul(h1 ^ (h1 >>> 13), 3266489909);
  return (4294967296 * (2097151 & h2) + (h1 >>> 0)).toString(16).padStart(14, '0');
}
function canceledError() { const e = new Error('canceled'); e.canceled = true; return e; }

// ------------------------------------------------------------------ worker pool
class WorkerPool {
  constructor(size) {
    this.size = size;
    this.workers = [];
    this.queue = [];
    this.seq = 0;
    for (let i = 0; i < size; i++) this.workers.push(this.spawn());
  }
  spawn() {
    const w = new Worker(new URL('./engine.worker.js', import.meta.url), { type: 'module' });
    const rec = { w, busy: false, sessKey: null, job: null };
    w.onmessage = (e) => this.onMessage(rec, e.data);
    w.onerror = (e) => { if (e && e.preventDefault) e.preventDefault(); this.onCrash(rec, (e && e.message) || 'worker-error'); };
    w.onmessageerror = () => this.onCrash(rec, 'worker-message-error');
    return rec;
  }
  onCrash(rec, msg) {
    const job = rec.job;
    rec.job = null;
    rec.busy = false;
    rec.sessKey = null;
    try { rec.w.terminate(); } catch (e) { /* ignore */ }
    const idx = this.workers.indexOf(rec);
    if (idx >= 0) this.workers[idx] = this.spawn();
    if (job) {
      const err = new Error(msg || 'worker-crash');
      err.code = 'worker-crash';
      job.reject(err);
    }
    this.pump();
  }
  onMessage(rec, msg) {
    if (!msg) return;
    if (msg.event) {
      const job = rec.job;
      if (job && job.id === msg.id && job.onEvent) job.onEvent(msg);
      return;
    }
    if (msg.id == null) return;
    const job = rec.job;
    if (!job || job.id !== msg.id) return;
    rec.job = null;
    rec.busy = false;
    if (msg.ok) {
      job.resolve(msg.result || {});
    } else {
      const err = new Error((msg.error && msg.error.message) || 'engine-error');
      err.code = msg.error && msg.error.code;
      if (err.code === 'need-source') rec.sessKey = null;
      job.reject(err);
    }
    this.pump();
  }
  run(type, makePayload, opts) {
    return new Promise((resolve, reject) => {
      this.queue.push({ id: ++this.seq, type, makePayload, resolve, reject, onEvent: (opts && opts.onEvent) || null });
      this.pump();
    });
  }
  pump() {
    for (let i = 0; i < this.workers.length; i++) {
      const rec = this.workers[i];
      if (rec.busy) continue;
      while (this.queue.length) {
        const q = this.queue.shift();
        rec.busy = true;
        const job = { id: q.id, resolve: q.resolve, reject: q.reject, onEvent: q.onEvent };
        rec.job = job;
        Promise.resolve().then(() => q.makePayload(rec)).then((out) => {
          rec.w.postMessage({ id: q.id, type: q.type, payload: out.payload }, out.transfer || []);
        }).catch((err) => {
          if (rec.job === job) { rec.job = null; rec.busy = false; }
          job.reject(err);
          this.pump();
        });
        break;
      }
    }
  }
  cancelAll() {
    const q = this.queue.splice(0);
    for (const item of q) { const err = new Error('canceled'); err.canceled = true; item.reject(err); }
    for (const rec of this.workers) { try { rec.w.postMessage({ cmd: 'cancel' }); } catch (e) { /* ignore */ } }
  }
  clear() { for (const rec of this.workers) { rec.sessKey = null; try { rec.w.postMessage({ cmd: 'clear' }); } catch (e) { /* ignore */ } } }
  destroy() {
    for (const rec of this.workers) { try { rec.w.terminate(); } catch (e) { /* ignore */ } }
    const q = this.queue.splice(0);
    for (const item of q) { const err = new Error('pool-destroyed'); err.canceled = true; item.reject(err); }
  }
}

function poolSizeFor(size) {
  const cores = navigator.hardwareConcurrency || 4;
  let n = Math.max(1, Math.min(3, cores - 1));
  const mem = Number(navigator.deviceMemory) || 8;
  if (mem <= 3 || size > 420 * 1048576) n = 1;
  else if (size > 120 * 1048576) n = Math.min(n, mem >= 8 ? 2 : 1);
  return n;
}
function ensurePool(size) {
  const n = poolSizeFor(size);
  if (!pool || pool.size !== n) {
    if (pool) pool.destroy();
    pool = new WorkerPool(n);
  }
  return pool;
}
function resetPool() {
  if (pool) { pool.destroy(); pool = null; }
}

async function getSourceBuffer() {
  const blob = S && (S.srcBlob || fileObj);
  if (!blob) {
    const err = new Error('الملف الأصلي غير متوفر.');
    err.code = 'no-source';
    throw err;
  }
  return blob.arrayBuffer();
}
async function ensureSrcBlob() {
  if (S && !S.srcBlob) {
    if (fileObj) S.srcBlob = fileObj;
    else {
      try { S.srcBlob = await store.fileGet('src:' + S.id); } catch (e) { S.srcBlob = null; }
    }
  }
  return S && S.srcBlob;
}
async function payloadWithSource(rec, key, base) {
  if (rec.sessKey === key) return { payload: Object.assign({ key }, base), transfer: [] };
  const buf = await getSourceBuffer();
  rec.sessKey = key;
  return { payload: Object.assign({ key, bytes: buf }, base), transfer: [buf] };
}

// ------------------------------------------------------------------ pdf.js helpers
function destroyPdfProxy() {
  const t = pdfProxyTask, p = pdfProxy;
  pdfProxy = null; pdfProxyTask = null; pdfProxyKey = null;
  if (!t && !p) return;
  try {
    const owner = t || p;
    const r = owner.destroy ? owner.destroy() : null;
    if (r && r.catch) r.catch(() => {});
  } catch (e) { /* ignore */ }
}
async function ensurePdfProxy() {
  if (pdfProxy && pdfProxyKey === S.id) return pdfProxy;
  destroyPdfProxy();
  const buf = await getSourceBuffer();
  const task = pdfjsLib.getDocument(Object.assign({ data: new Uint8Array(buf) }, PDFJS_OPTS));
  pdfProxyTask = task;
  pdfProxy = await task.promise;
  pdfProxyKey = S.id;
  return pdfProxy;
}

async function renderRasterPage(proxy, pno, rotExtra, cropBox, dpi) {
  const page = await proxy.getPage(pno + 1);
  const pageRot = page.rotate || 0;
  const totalRot = (((pageRot + rotExtra) % 360) + 360) % 360;
  const scale = dpi / 72;
  const vp = page.getViewport({ scale, rotation: totalRot });
  const vp1 = page.getViewport({ scale: 1, rotation: totalRot });
  const w = Math.max(1, Math.round(vp.width));
  const h = Math.max(1, Math.round(vp.height));
  let canvas = new OffscreenCanvas(w, h);
  let cx = canvas.getContext('2d', { alpha: false, willReadFrequently: true });
  cx.fillStyle = '#FFFFFF';
  cx.fillRect(0, 0, w, h);
  await page.render({ canvasContext: cx, canvas, viewport: vp }).promise;
  let ptsW = vp1.width;
  let ptsH = vp1.height;
  let outCanvas = canvas;
  if (cropBox && cropBox.length === 4) {
    const [x0, y0, x1, y1] = cropBox;
    const c = [[x0, y0], [x1, y0], [x0, y1], [x1, y1]].map(([x, y]) => vp.convertToViewportPoint(x, y));
    const xs = c.map((p) => p[0]), ys = c.map((p) => p[1]);
    const sx = Math.max(0, Math.floor(Math.min.apply(null, xs)));
    const sy = Math.max(0, Math.floor(Math.min.apply(null, ys)));
    const ex = Math.min(w, Math.ceil(Math.max.apply(null, xs)));
    const ey = Math.min(h, Math.ceil(Math.max.apply(null, ys)));
    const cw = Math.max(1, ex - sx), ch = Math.max(1, ey - sy);
    outCanvas = new OffscreenCanvas(cw, ch);
    const ocx = outCanvas.getContext('2d', { alpha: false, willReadFrequently: true });
    ocx.fillStyle = '#FFFFFF';
    ocx.fillRect(0, 0, cw, ch);
    ocx.drawImage(canvas, sx, sy, cw, ch, 0, 0, cw, ch);
    if (totalRot === 90 || totalRot === 270) { ptsW = y1 - y0; ptsH = x1 - x0; }
    else { ptsW = x1 - x0; ptsH = y1 - y0; }
  }
  const data = outCanvas.getContext('2d').getImageData(0, 0, outCanvas.width, outCanvas.height);
  try { page.cleanup(); } catch (e) { /* ignore */ }
  return { imageData: data, w: outCanvas.width, h: outCanvas.height, ptsW, ptsH };
}

async function computeCropBoxes(effPages, onProgress) {
  const proxy = await ensurePdfProxy();
  const boxes = {};
  const scale = 0.5;
  const pad = 6;
  for (let k = 0; k < effPages.length; k++) {
    if (cancelRequested) throw canceledError();
    const pno = effPages[k];
    try {
      const page = await proxy.getPage(pno + 1);
      const viewport = page.getViewport({ scale, rotation: 0 });
      const w = Math.max(1, Math.ceil(viewport.width));
      const h = Math.max(1, Math.ceil(viewport.height));
      if (w * h <= 1600 * 1600) {
        const oc = new OffscreenCanvas(w, h);
        const cx = oc.getContext('2d', { alpha: false, willReadFrequently: true });
        cx.fillStyle = '#FFFFFF';
        cx.fillRect(0, 0, w, h);
        await page.render({ canvasContext: cx, canvas: oc, viewport }).promise;
        const data = cx.getImageData(0, 0, w, h).data;
        let x0 = w, y0 = h, x1 = -1, y1 = -1;
        for (let y = 0; y < h; y++) {
          const off = y * w * 4;
          for (let x = 0; x < w; x++) {
            const o = off + x * 4;
            if (data[o] < 244 || data[o + 1] < 244 || data[o + 2] < 244) {
              if (x < x0) x0 = x;
              if (x + 1 > x1) x1 = x + 1;
              if (y < y0) y0 = y;
              if (y + 1 > y1) y1 = y + 1;
            }
          }
        }
        if (x1 > 0) {
          const view = viewport.viewBox;
          const vx0 = view[0], vy0 = view[1], vx1 = view[2], vy1 = view[3];
          const pw = vx1 - vx0, ph = vy1 - vy0;
          const cx0 = Math.max(vx0, vx0 + x0 / scale - pad);
          const cx1 = Math.min(vx1, vx0 + x1 / scale + pad);
          const cy1 = Math.min(vy1, vy1 - y0 / scale + pad);
          const cy0 = Math.max(vy0, vy1 - y1 / scale - pad);
          const cw = cx1 - cx0, ch = cy1 - cy0;
          if (cw > 4 && ch > 4 && cw >= pw * 0.3 && ch >= ph * 0.3 && cw * ch < pw * ph * 0.97) {
            boxes[String(pno)] = [Math.round(cx0 * 100) / 100, Math.round(cy0 * 100) / 100, Math.round(cx1 * 100) / 100, Math.round(cy1 * 100) / 100];
          }
        }
      }
      try { page.cleanup(); } catch (e) { /* ignore */ }
    } catch (e) { /* skip page */ }
    if (onProgress) onProgress(k + 1, effPages.length);
    if (k % 3 === 2) await sleep(0);
  }
  return boxes;
}

async function verifyOutput(outBytes, expectedPages) {
  let doc = null, task = null;
  try {
    const copy = outBytes.slice();
    task = pdfjsLib.getDocument(Object.assign({ data: copy }, PDFJS_OPTS));
    doc = await task.promise;
    if (doc.numPages !== expectedPages) return { ok: false, error: 'عدد الصفحات في الناتج غير مطابق' };
    const list = expectedPages > 0 ? Array.from(new Set([1, expectedPages])) : [];
    for (const pno of list) {
      const page = await doc.getPage(pno);
      const vp = page.getViewport({ scale: 0.4 });
      const oc = new OffscreenCanvas(Math.max(1, Math.ceil(vp.width)), Math.max(1, Math.ceil(vp.height)));
      const cx = oc.getContext('2d', { alpha: false });
      cx.fillStyle = '#FFFFFF';
      cx.fillRect(0, 0, oc.width, oc.height);
      await page.render({ canvasContext: cx, canvas: oc, viewport: vp }).promise;
      try { page.cleanup(); } catch (e) { /* ignore */ }
    }
    return { ok: true };
  } catch (e) {
    return { ok: false, error: 'تعذّر فتح الملف الناتج للتحقق منه' };
  } finally {
    const owner = task || doc;
    if (owner) {
      try {
        const r = owner.destroy ? owner.destroy() : null;
        if (r && r.catch) r.catch(() => {});
      } catch (e) { /* ignore */ }
    }
  }
}

// ------------------------------------------------------------------ persistence
function buildMeta() {
  if (!S) return null;
  const now = Date.now();
  return {
    v: 1, id: S.id, filename: S.filename, size: S.size, lastModified: S.lastModified || 0,
    pagesTotal: S.pagesTotal, inventory: S.inventory, status: S.status, job: S.job,
    progress: S.progress, result: S.result, error: S.error || null,
    answer: S.answer, targetMb: S.targetMb, edits: S.edits, qualityLevel: S.qualityLevel,
    resultHasOutput: !!S.hasOutput, minSize: S.minSize || 0, consentSize: S.consentSize || 0,
    allowLowerAvail: !!S.allowLowerAvail,
    createdAt: S.createdAt || now, updatedAt: now, expiresAt: now + TTL,
  };
}
function persist(force) {
  if (!S) return;
  const doWrite = () => {
    saveTimer = null;
    lastSave = Date.now();
    const m = buildMeta();
    store.metaPut(m).catch(() => { if (S) S.storageWarn = true; });
  };
  if (force) {
    if (saveTimer) { clearTimeout(saveTimer); saveTimer = null; }
    doWrite();
    return;
  }
  const wait = 700 - (Date.now() - lastSave);
  if (wait <= 0) doWrite();
  else if (!saveTimer) saveTimer = setTimeout(doWrite, wait);
}

// ------------------------------------------------------------------ progress
function elapsedSec() {
  const j = S && S.job;
  if (!j) return 0;
  let ms = j.elapsedBase || 0;
  if (j.segmentStart && S.status === 'running') ms += Math.max(0, Date.now() - j.segmentStart);
  return Math.round(ms / 100) / 10;
}
function stopSegment(job) {
  if (job && job.segmentStart) {
    job.elapsedBase = (job.elapsedBase || 0) + Math.max(0, Date.now() - job.segmentStart);
    job.segmentStart = null;
  }
}
function setProgress(percent, stage, detail, done, total, estSize) {
  if (!S) return;
  const prev = S.progress || {};
  const att = S.job ? S.job.attempt : 0;
  let pct = Math.max(0, Math.min(100, percent));
  if (S.status === 'running' && prev.attempt === att) pct = Math.max(pct, Number(prev.percent) || 0);
  let est = null;
  if (estSize != null) est = Math.round(estSize);
  else if (prev.attempt === att && prev.estSize != null) est = prev.estSize;
  S.progress = {
    percent: Math.round(pct * 100) / 100, stage, detail,
    done: Math.round(done || 0), total: Math.round(total || 0),
    estSize: est, attempt: att, updatedAt: Date.now(),
  };
  paintProgress();
  persist(false);
}

function paintProgress() {
  if (!S) return;
  const p = S.progress || {};
  const pct = Math.max(0, Math.min(100, Number(p.percent) || 0));
  $('bar').style.width = pct.toFixed(1) + '%';
  $('barWrap').setAttribute('aria-valuenow', String(Math.round(pct)));
  $('pct').textContent = Math.round(pct) + '%';
  $('stage').textContent = p.stage || 'جاري الضغط';
  $('detail').textContent = p.detail || '';
  const parts = [];
  if (p.estSize) parts.push('الحجم المتوقع: ' + fmtMB(p.estSize) + ' ميجا');
  if (S.job && S.job.targetBytes && S.status !== 'opening') parts.push('الهدف ' + fmtGoal(S.job.targetBytes / 1048576));
  if (S.job && S.status !== 'opening' && (S.status === 'running' || S.status === 'paused')) parts.push('مضى ' + fmtDur(elapsedSec()));
  $('pmeta').textContent = parts.join(' · ');
  let hint = '';
  if (S.status === 'running') hint = 'العملية تجري داخل متصفحك. لا تغلق الصفحة؛ إن أُغلقت يمكنك الإكمال عند العودة.';
  else if (S.storageWarn) hint = 'مساحة التخزين في المتصفح ممتلئة؛ ستكتمل العملية لكن الاستكمال بعد إغلاق الصفحة غير متاح.';
  $('runHint').textContent = hint;
  show('runHint', !!hint);
  paintBg();
}

function paintBg() {
  const on = !!(S && S.status === 'running' && background && !formOverride);
  show('bgbar', on);
  if (on) {
    const pct = Math.max(0, Math.min(100, Number((S.progress || {}).percent) || 0));
    $('bgbarText').textContent = 'العملية مستمرة في الخلفية — ' + Math.round(pct) + '%';
    $('bgbarBar').style.width = pct.toFixed(1) + '%';
  }
}

// ------------------------------------------------------------------ form helpers
function parsePages(str, total) {
  const out = {}, count = 0;
  const t = (str || '').trim();
  if (!t) return { list: [], bad: '' };
  const parts = t.split(/[\s,،;]+/).filter(Boolean);
  for (const part of parts) {
    const m = /^(\d+)(?:\s*[-–]\s*(\d+))?$/.exec(part);
    if (!m) return { list: [], bad: 'صيغة غير صحيحة: ' + part };
    let a = parseInt(m[1], 10), b = m[2] ? parseInt(m[2], 10) : a;
    if (a > b) { const tmp = a; a = b; b = tmp; }
    if (a < 1 || b > total) return { list: [], bad: 'الصفحة خارج النطاق (1 إلى ' + total + ')' };
    if (b - a > 5000) return { list: [], bad: 'النطاق كبير جداً' };
    for (let i = a; i <= b; i++) { if (!out[i - 1]) { out[i - 1] = true; } }
  }
  const list = Object.keys(out).map(Number).sort((x, y) => x - y);
  return { list, bad: '' };
}

function paintAnswer() {
  document.querySelectorAll('[data-img]').forEach((b) => {
    const on = b.dataset.img === formAnswer;
    b.classList.toggle('primary', on);
    b.classList.toggle('secondary', !on);
    b.setAttribute('aria-pressed', on ? 'true' : 'false');
  });
  $('answerHint').textContent = formAnswer === 'yes'
    ? 'سنحافظ على وضوح الصور ونضغط بحذر.'
    : formAnswer === 'no'
      ? 'سنضغط بقوة أكبر، وستبقى الحروف واضحة.'
      : 'اختر «نعم» لنحافظ على دقة الصور، أو «لا» لضغط أقوى للنصوص.';
}

function fillForm() {
  if (!S) return;
  formAnswer = (S.answer === 'yes' || S.answer === 'no') ? S.answer : null;
  paintAnswer();
  const ed = S.edits || {};
  $('excludePages').value = (ed.exclude || []).map((i) => i + 1).join('، ');
  const rotKeys = Object.keys(ed.rotate || {}).map(Number).sort((a, b) => a - b);
  $('rotatePages').value = rotKeys.map((i) => i + 1).join('، ');
  $('rotateDeg').value = rotKeys.length ? String(ed.rotate[String(rotKeys[0])]) : '90';
  $('cropBox').checked = !!ed.crop;
  $('quality').value = String(S.qualityLevel != null ? Math.max(0, Math.min(3, S.qualityLevel)) : 3);
  const defTarget = S.size ? (S.size * 0.75) / 1048576 : 100;
  $('target').value = S.targetMb != null ? String(Math.round(Number(S.targetMb) * 100) / 100) : String(Math.round(defTarget * 100) / 100);
  show('editPanel', false);
  $('editToggle').setAttribute('aria-expanded', 'false');
  $('editToggle').textContent = 'خيارات التحرير قبل الضغط ▾';
  formError = '';
  show('formError', false);
}

function updateForm() {
  if (!S) return;
  paintAnswer();
  const raw = $('target').value.trim();
  const v = raw === '' ? NaN : Number(raw);
  let err = '';
  if (!isFinite(v) || v <= 0) err = 'اكتب الحجم المطلوب بالميجا.';
  else if (v * 1048576 >= S.size) err = 'ملفك ' + fmtMB(S.size) + ' ميجا أصلاً. اكتب حجماً أصغر من ذلك.';
  let soft = '';
  if (!err && v * 1048576 < S.size * 0.08) soft = 'قد لا نبلغ ' + fmtGoal(v) + ' مع الحفاظ على الوضوح. سنحاول، وسنخبرك بالنتيجة.';
  $('targetNote').textContent = err || soft;
  $('targetNote').classList.toggle('warn', !!err);
  show('targetNote', !!(err || soft));

  const total = S.pagesTotal || 0;
  const ex = parsePages($('excludePages').value, total);
  const rot = parsePages($('rotatePages').value, total);
  let en = '';
  if (ex.bad) en = 'حذف الصفحات: ' + ex.bad;
  else if (rot.bad) en = 'التدوير: ' + rot.bad;
  else {
    const bits = [];
    if (ex.list.length) {
      const approx = S.size * ex.list.length / Math.max(1, total);
      bits.push('سيُحذف ' + ex.list.length + ' صفحة (نحو ' + fmtMB(approx) + ' ميجا).');
    }
    if (rot.list.length) bits.push('ستُدار ' + rot.list.length + ' صفحة بزاوية ' + $('rotateDeg').value + '°.');
    if ($('cropBox').checked) bits.push('ستُقص الهوامش البيضاء الواسعة.');
    en = bits.join(' ');
  }
  $('editNote').textContent = en;
  $('editNote').classList.toggle('warn', !!(ex.bad || rot.bad));
  show('editNote', !!en);

  $('qualityLabel').textContent = QUALITY_LABELS[Number($('quality').value) || 0];
  show('qualityRow', formAnswer !== 'no');

  const inv = S.inventory || {};
  const autoPages = Number(inv.colored_image_pages) || 0;
  const autoCount = Number(inv.total_images) || 0;
  let autoText = '';
  if (formAnswer === 'no' && autoPages >= 2 && total && autoPages / total >= 0.2) {
    autoText = 'لاحظنا صوراً أو رسومات في ' + autoPages + ' صفحة. مع «نص فقط» قد تتغير الصور بدرجة أكبر، وإن لم يكفِ الضغط البنيوي سنعيد بناء الصفحات كصور بعد موافقتك.';
  } else if (formAnswer === 'yes' && autoCount === 0) {
    autoText = 'لم نجد صوراً كبيرة في الملف، لكننا سنضغط بالطريقة الحذرة التي اخترتها.';
  }
  $('autoNote').textContent = autoText;
  show('autoNote', !!autoText);

  const can = !err && !!formAnswer && !!total && S.status !== 'opening';
  $('go').disabled = !can;
  $('go').setAttribute('aria-disabled', can ? 'false' : 'true');
  $('estimateNote').textContent = can ? ('سنحاول أن يكون الناتج ' + fmtGoal(v) + ' أو أقل، من ' + fmtMB(S.size) + ' ميجا. المعالجة تجري على جهازك.') : '';
  show('estimateNote', can);
  $('formError').textContent = formError || '';
  show('formError', !!formError);
}

// ------------------------------------------------------------------ render
function statusLabel(st) {
  switch (st) {
    case 'opening': return 'جارٍ التحليل';
    case 'ready': return 'جاهز للضغط';
    case 'running': return 'قيد الضغط';
    case 'paused': return 'متوقف مؤقتاً';
    case 'done': return 'تم';
    case 'failed': return 'تعذّر';
    default: return '';
  }
}

function render() {
  const st = S ? S.status : null;
  show('resumeBanner', !!banner);
  if (banner) {
    $('resumeText').textContent = banner.text;
    $('resumeBtn').textContent = banner.btn || 'أكمل';
    show('resumeBtn', !!banner.btn);
    $('resumeBtn2').textContent = banner.btn2 || 'ابدأ من جديد';
    show('resumeBtn2', !!banner.btn2);
  }
  if (!S) {
    show('card', false);
    paintBg();
    return;
  }
  show('card', true);
  $('fname').textContent = S.filename || 'ملفك.pdf';
  let sub = fmtMB(S.size) + ' ميجا';
  if (S.pagesTotal) sub += ' · ' + S.pagesTotal + ' صفحة';
  const sl = statusLabel(st);
  if (sl) sub += ' · ' + sl;
  $('fmeta').textContent = sub;

  const overridable = ['done', 'unreachable', 'needs_consent', 'failed'].indexOf(st) !== -1;
  const showForm = (st === 'ready') || (formOverride && overridable);
  show('formBox', showForm);
  if (showForm) {
    const fk = S.id + '|' + st + '|' + (formOverride ? 'edit' : 'form');
    if (fk !== formRenderKey) { formRenderKey = fk; fillForm(); }
    updateForm();
  } else {
    formRenderKey = null;
  }

  const progStates = ['opening', 'running', 'paused', 'unreachable', 'needs_consent', 'done', 'failed'];
  let showProg = !showForm && progStates.indexOf(st) !== -1;
  if (background && st === 'running' && !formOverride) showProg = false;
  show('progressBox', showProg);

  show('pausedBox', false); show('unreachBox', false); show('consentBox', false);
  show('errorBox', false); show('result', false);
  show('runActions', st === 'running');

  if (showProg) {
    paintProgress();
    if (st === 'paused') {
      const pp = S.progress || {};
      $('pausedText').textContent = 'توقفنا عند ' + Math.round(Number(pp.percent) || 0) + '%. نكمل من هناك، لا نبدأ من جديد.';
      show('pausedBox', true);
    } else if (st === 'unreachable') {
      $('unreachText').textContent = (S.job && S.job.answer === 'no')
        ? ('أقل حجم ممكن بعد إعادة بناء الصفحات كصور هو ' + fmtMB(S.minSize || 0) + ' ميجا. اختر: تثبيت هذا الحد، أو تغيير الهدف.')
        : ('أقل حجم ممكن مع الحفاظ على كامل الجودة هو ' + fmtMB(S.minSize || 0) + ' ميجا. اختر: تثبيت هذا الحد، أو السماح بجودة أقل.');
      show('btnAllowLower', !!S.allowLowerAvail);
      show('unreachBox', true);
    } else if (st === 'needs_consent') {
      $('consentText').textContent = 'النص بعد التنظيف والضغط البنيوي ' + fmtMB(S.consentSize || 0) + ' ميجا، وهو أكبر من هدفك. لبلوغ الهدف نعيد بناء الصفحات كصور عند 200 نقطة/بوصة بجودة 75. سيصبح النص غير قابل للبحث.';
      show('consentBox', true);
    } else if (st === 'failed') {
      $('errorText').textContent = S.error || 'تعذّر إتمام العملية.';
      show('errorBox', true);
    } else if (st === 'done') {
      const r = S.result || {};
      $('resBig').textContent = r.missedTarget
        ? ('تم. ' + fmtMB(r.outputSize) + ' ميجا — أقل حجم ممكن')
        : ('تم. ' + fmtMB(r.outputSize) + ' ميجا بدل ' + fmtMB(r.sourceSize) + ' ميجا');
      $('resOk').textContent = ((r.savedPct != null && r.savedPct >= 0)
        ? ('وفّرت ' + r.savedPct + '% من الحجم')
        : ('الحجم الناتج ' + fmtMB(r.outputSize) + ' ميجا (الأصل ' + fmtMB(r.sourceSize) + ' ميجا)'))
        + ' · ' + (r.mode === 'structural' ? 'النص قابل للبحث' : 'جودة الصور: ' + (r.qualityLabel || '—'))
        + ' · المدة ' + fmtDur(r.elapsedS);
      const rn = $('resNote');
      rn.textContent = r.missedTarget
        ? ('لم نبلغ هدف ' + fmtGoal((r.targetBytes || 0) / 1048576) + ' دون كسر الجودة، فثبّتنا أقل حجم ممكن كما اخترت.' + (r.qualityNote ? ' (' + r.qualityNote + ')' : ''))
        : (r.qualityNote || '');
      show('resNote', !!rn.textContent);
      $('resName').textContent = 'اسم الملف: ' + (r.downloadName || 'ملف_مضغوط.pdf');
      const nameInput = $('outName');
      if (nameInput) { nameInput.value = outName || (r.downloadName || 'ملف_مضغوط.pdf'); }
      const dl = outUrl || '#';
      if ($('dlLink').getAttribute('href') !== dl) { $('dlLink').setAttribute('href', dl); $('pvLink').setAttribute('href', dl); }
      show('result', true);
      show('shareBtn', true);
    }
  }
  paintBg();
}

// ------------------------------------------------------------------ messages
function renderDropError() {
  $('dropError').textContent = dropErrMsg || '';
  show('dropError', !!dropErrMsg);
}

function humanError(e) {
  if (!e) return 'تعذّر إتمام العملية.';
  if (e.code === 'worker-crash') return 'توقف أحد أجزاء المعالجة داخل المتصفح. أعد المحاولة، وإن تكرر فأغلق بعض التبويبات ثم حاول.';
  if (/out of memory|allocation|array buffer/i.test(e.message || '')) return 'الملف كبير على ذاكرة المتصفح. أغلق تبويبات أخرى أو جرّب جهازاً بذاكرة أكبر.';
  if (e.code === 'no-source') return 'الملف الأصلي لم يعد متوفراً في المتصفح. ارفع الملف مرة أخرى.';
  if (/^copy:/.test(e.message || '')) return 'تعذّر نسخ صفحات الملف؛ قد تكون بنيته غير معتادة.';
  return 'تعذّر إتمام العملية: ' + (e.message || 'خطأ غير معروف');
}

function resetOutput() {
  if (outUrl) { try { URL.revokeObjectURL(outUrl); } catch (e) { /* ignore */ } }
  outUrl = null; outName = ''; outBlob = null; shareUrl = null;
  if (S) { S.hasOutput = false; S.result = null; }
}
async function clearOutput() {
  resetOutput();
  if (S) await store.fileDelete('out:' + S.id).catch(() => {});
}

async function removeSession() {
  cancelRequested = true;
  if (pool && running) pool.cancelAll();
  const id = S && S.id;
  resetPool();
  running = false;
  destroyPdfProxy();
  if (outUrl) { try { URL.revokeObjectURL(outUrl); } catch (e) { /* ignore */ } }
  outUrl = null; outName = ''; outBlob = null; shareUrl = null;
  if (id) {
    try { await store.deleteSession(id); } catch (e) { /* ignore */ }
    try { await store.metaDelete(); } catch (e) { /* ignore */ }
  }
  if (saveTimer) { clearTimeout(saveTimer); saveTimer = null; }
  S = null; fileObj = null; formAnswer = null; formOverride = false; formRenderKey = null;
  background = false; dropErrMsg = ''; formError = ''; banner = null; memUnits.clear(); pilotMemo.clear(); cropMemo = null;
  $('drop').classList.remove('busy');
  renderDropError();
  render();
}

// ------------------------------------------------------------------ choose / plans
function effPages(job) {
  const ex = new Set((job.edits && job.edits.exclude) || []);
  const out = [];
  for (let i = 0; i < (S.pagesTotal || 0); i++) if (!ex.has(i)) out.push(i);
  return out;
}

function buildPlan(job, mode, params, eff) {
  // Structural cleanup runs as one unit: splitting pages would duplicate shared fonts
  // and other resources when the units are merged again.
  const units = core.splitUnits(eff, S.inventory.page_info, mode === 'structural' ? 1 : TARGET_UNITS);
  const counts = units.map((u) => u.map((p) => Number((S.inventory.page_info[p] || {}).img_count) || 0));
  const key = JSON.stringify({ mode, params, edits: job.edits, units, srcSize: S.size });
  return {
    hash: hashStr(key), mode, params, units, unit_counts: counts,
    expected_pages: eff.length, eff: eff.slice(), edits: job.edits,
  };
}

async function measureCandidate(job, plan, mode, params, sample, eff) {
  const cacheKey = hashStr(JSON.stringify({ m: mode, p: params, e: job.edits, s: sample, sz: S.size }));
  let sz = pilotMemo.get(cacheKey);
  if (sz == null) {
    sz = await store.pilotGet(S.id, cacheKey).catch(() => null);
    if (sz != null) pilotMemo.set(cacheKey, sz);
  }
  if (sz != null) return sz;
  if (mode === 'raster') {
    const P_ = ensurePool(S.size);
    const rs = await rasterizePages(sample, job.edits, job.cropBoxes || null, params, null);
    const assembled = await P_.run('assembleRaster', () => ({ payload: { pages: rs.map((r) => ({ jpeg: r.jpeg.byteOffset === 0 && r.jpeg.byteLength === r.jpeg.buffer.byteLength ? r.jpeg.buffer : r.jpeg.slice().buffer, ptsW: r.ptsW, ptsH: r.ptsH })) }, transfer: rs.map((r) => (r.jpeg.byteOffset === 0 && r.jpeg.byteLength === r.jpeg.buffer.byteLength ? r.jpeg.buffer : r.jpeg.slice().buffer)) }));
    sz = assembled.bytes.byteLength;
  } else {
    const P_ = ensurePool(S.size);
    const r = await P_.run('measure', (rec) => payloadWithSource(rec, S.id, {
      mode, params, pages: sample, edits: job.edits, cropBoxes: job.cropBoxes || null,
    }));
    sz = r.size;
  }
  pilotMemo.set(cacheKey, sz);
  try { await store.pilotPut(S.id, cacheKey, sz); } catch (e) { /* storage full: keep in memory */ }
  return sz;
}

async function chooseCandidate(job, mode, ladder, sample, eff) {
  let lastIdx = 0, lastEst = 0;
  // Trial the ladder in parallel: while trial i is evaluated, the next trials are
  // already running on the other workers. Results are cached, so a trial is never paid twice.
  const W = Math.max(1, Math.min(3, mode === 'images' ? ensurePool(S.size).size : 1));
  const ahead = new Map();
  let nextToStart = 0;
  const start = (k) => {
    if (k >= ladder.length || ahead.has(k)) return;
    const p = measureCandidate(job, null, mode, ladder[k], sample, eff);
    p.catch(() => { /* handled when awaited; late rejections are ignored */ });
    ahead.set(k, p);
  };
  for (let i = 0; i < ladder.length; i++) {
    if (cancelRequested) throw canceledError();
    while (nextToStart < ladder.length && nextToStart < i + W) { start(nextToStart); nextToStart++; }
    setProgress(5 + 4.0 * i / Math.max(1, ladder.length), 'اختيار إعداد الضغط',
      'نعاير الإعداد المناسب — تجربة ' + (i + 1) + ' من ' + ladder.length, i, ladder.length, lastEst || undefined);
    await sleep(0);
    const sz = await ahead.get(i);
    ahead.delete(i);
    const est = Math.round(sz / Math.max(1, sample.length) * eff.length);
    lastIdx = i; lastEst = est;
    if (est <= job.targetBytes) return { idx: i, est, fit: true, lastIdx: i };
  }
  return { idx: null, est: lastEst, fit: false, lastIdx };
}

// ------------------------------------------------------------------ raster pipeline
async function rasterizePages(pages, edits, cropBoxes, params, onPageDone) {
  const proxy = await ensurePdfProxy();
  const P_ = ensurePool(S.size);
  const results = new Array(pages.length);
  // One page in flight per call: several units run in parallel, so the workers stay
  // busy while the browser keeps only a few full-page bitmaps in memory.
  for (let k = 0; k < pages.length; k++) {
    if (cancelRequested) throw canceledError();
    const pno = pages[k];
    const rm = (edits && edits.rotate) || {};
    const rot = Number(rm[String(pno)] || rm[pno] || 0);
    const cb = edits && edits.crop && cropBoxes ? cropBoxes[String(pno)] : null;
    const r = await renderRasterPage(proxy, pno, rot, cb, params.dpi);
    if (cancelRequested) throw canceledError();
    let buf = r.imageData.data.buffer;
    if (r.imageData.data.byteOffset !== 0 || buf.byteLength !== r.w * r.h * 4) buf = r.imageData.data.slice().buffer;
    const enc = await P_.run('encode', () => ({ payload: { rgba: buf, w: r.w, h: r.h, q: params.q, sub: params.sub }, transfer: [buf] }));
    if (enc.canceled) throw canceledError();
    results[k] = { jpeg: new Uint8Array(enc.jpeg), ptsW: r.ptsW, ptsH: r.ptsH };
    if (onPageDone) onPageDone(k);
  }
  return results;
}

async function dropOtherUnits(keepHash) {
  for (const k of Array.from(memUnits.keys())) {
    if (k.indexOf(keepHash + '|') !== 0) memUnits.delete(k);
  }
  await store.deleteUnitsExcept(S.id, keepHash).catch(() => {});
}

// ------------------------------------------------------------------ run plan
async function runPlan(plan) {
  const job = S.job;
  const mode = plan.mode, params = plan.params, edits = job.edits, cropBoxes = job.cropBoxes || null;
  const cfg = plan.hash;
  await dropOtherUnits(cfg);
  let stored = [];
  try { stored = await store.unitList(S.id, cfg); } catch (e) { stored = []; }
  const done = new Map();
  for (const u of stored) {
    if (u && u.idx >= 0 && u.idx < plan.units.length && u.pagesDone === plan.units[u.idx].length) done.set(u.idx, u);
  }
  for (const [key, u] of memUnits) {
    if (key.indexOf(cfg + '|') !== 0) continue;
    const k = Number(key.slice(cfg.length + 1));
    if (!done.has(k) && k >= 0 && k < plan.units.length && u.pagesDone === plan.units[k].length) done.set(k, u);
  }
  const totalPages = plan.units.reduce((a, u) => a + u.length, 0);
  const totalImages = plan.unit_counts.reduce((a, c) => a + c.reduce((x, y) => x + y, 0), 0);
  let pagesDone = 0, imagesDone = 0, doneBytes = 0;
  for (const u of done.values()) { pagesDone += u.pagesDone; imagesDone += u.imagesDone; doneBytes += u.bytes.length; }
  let avgPerPage = pagesDone ? doneBytes / pagesDone : null;
  const live = new Map();
  let lastPub = 0;

  const publish = (force) => {
    if (!force && Date.now() - lastPub < 90) return;
    lastPub = Date.now();
    let pd = pagesDone, idn = imagesDone;
    for (const [k, v] of live) {
      pd += Math.min(v.pages, plan.units[k].length);
      idn += Math.min(v.images, plan.unit_counts[k].reduce((a, b) => a + b, 0));
    }
    pd = Math.min(pd, totalPages);
    idn = Math.min(idn, totalImages);
    let pct, stage, detail;
    if (mode === 'images' && totalImages > 0) {
      pct = 5 + 55 * (idn / totalImages) + 25 * (pd / totalPages);
      stage = 'ضغط الصور'; detail = 'ضغط الصور — ' + pd + ' من ' + totalPages;
    } else if (mode === 'images') {
      pct = 5 + 80 * (pd / totalPages);
      stage = 'ضغط الصفحات والخطوط'; detail = 'ضغط الصفحات — ' + pd + ' من ' + totalPages;
    } else if (mode === 'structural') {
      pct = 5 + 80 * (pd / totalPages);
      stage = 'ضغط الصفحات والخطوط'; detail = 'ضغط الصفحات والخطوط — ' + pd + ' من ' + totalPages;
    } else {
      pct = 5 + 80 * (pd / totalPages);
      stage = 'إعادة بناء الصفحات'; detail = 'إعادة بناء الصفحات — ' + pd + ' من ' + totalPages;
    }
    pct = Math.min(pct, 84.9);
    const est = avgPerPage != null ? Math.round(doneBytes + avgPerPage * (totalPages - pd)) : null;
    setProgress(pct, stage, detail, pd, totalPages, est);
  };
  publish(true);

  const pending = [];
  for (let k = 0; k < plan.units.length; k++) if (!done.has(k)) pending.push(k);

  if (pending.length) {
    if (cancelRequested) throw canceledError();
    const P_ = ensurePool(S.size);
    const slots = P_.size;
    let nextPtr = 0, active = 0;

    const runOne = async (k) => {
      const counts = plan.unit_counts[k];
      if (mode === 'raster') {
        const rs = await rasterizePages(plan.units[k], edits, cropBoxes, params, (pi) => {
          live.set(k, { pages: pi + 1, images: 0 });
          publish(false);
        });
        const bufs = rs.map((r) => (r.jpeg.byteOffset === 0 && r.jpeg.byteLength === r.jpeg.buffer.byteLength ? r.jpeg.buffer : r.jpeg.slice().buffer));
        const assembled = await P_.run('assembleRaster', () => ({ payload: { pages: rs.map((r, i) => ({ jpeg: bufs[i], ptsW: r.ptsW, ptsH: r.ptsH })) }, transfer: bufs }));
        return { bytes: new Uint8Array(assembled.bytes), pagesDone: plan.units[k].length, imagesDone: 0, stats: null };
      }
      let attempts = 0;
      for (;;) {
        attempts++;
        try {
          const res = await P_.run('unit', (rec) => payloadWithSource(rec, S.id, {
            mode, params, pages: plan.units[k], edits, cropBoxes, counts,
          }), {
            onEvent: (ev) => {
              if (ev.event === 'unitProgress') { live.set(k, { pages: ev.pagesDone, images: ev.imagesDone }); publish(false); }
            },
          });
          if (res.canceled) return { canceled: true };
          return { bytes: new Uint8Array(res.bytes), pagesDone: plan.units[k].length, imagesDone: counts.reduce((a, b) => a + b, 0), stats: res.stats };
        } catch (e) {
          if ((e && e.code === 'worker-crash') && attempts < 2 && !cancelRequested) { await sleep(250); continue; }
          throw e;
        }
      }
    };

    await new Promise((resolve, reject) => {
      let failed = false;
      const launch = () => {
        if (failed) return;
        if (cancelRequested) {
          if (active === 0) reject(canceledError());
          return;
        }
        while (active < slots && nextPtr < pending.length) {
          const k = pending[nextPtr++];
          active++;
          runOne(k).then((r) => {
            active--;
            live.delete(k);
            if (failed) return;
            if (r.canceled) { launch(); return; }
            const rec = { bytes: r.bytes, pagesDone: r.pagesDone, imagesDone: r.imagesDone, stats: r.stats || null };
            done.set(k, rec);
            pagesDone += rec.pagesDone; imagesDone += rec.imagesDone; doneBytes += rec.bytes.length;
            avgPerPage = pagesDone ? doneBytes / pagesDone : avgPerPage;
            memUnits.set(cfg + '|' + k, rec);
            publish(true);
            store.unitPut(S.id, cfg, k, rec).catch(() => { if (S) S.storageWarn = true; }).then(() => launch());
          }, (err) => {
            active--;
            if (failed) return;
            if (err && err.canceled) { launch(); return; }
            failed = true;
            reject(err);
          });
        }
        if (active === 0 && nextPtr >= pending.length) resolve();
      };
      launch();
    });
  }

  const units = [];
  const imgStats = { changed: 0, skipped: 0 };
  for (let k = 0; k < plan.units.length; k++) {
    const u = done.get(k);
    if (!u) throw new Error('جزء مفقود قبل التجميع');
    units.push(u);
    if (u.stats) { imgStats.changed += Number(u.stats.changed) || 0; imgStats.skipped += Number(u.stats.skipped) || 0; }
  }
  return { units, size: units.reduce((a, u) => a + u.bytes.length, 0), pages: totalPages, stats: imgStats };
}

// ------------------------------------------------------------------ finalize
function buildResult(job, plan, size, pages, elapsed, missed, imgStats) {
  const p = plan.params, mode = plan.mode, target = job.targetBytes, src = S.size;
  let label, note;
  if (job.answer === 'yes') {
    const ch = imgStats ? imgStats.changed : 0, sk = imgStats ? imgStats.skipped : 0;
    if (ch === 0) {
      label = 'الصور كما هي دون إعادة ترميز';
      note = sk > 0 ? 'لم نُعد ترميز الصور: إعادة الترميز لم تُصغّرها دون فقدان الجودة.' : 'لا صور قابلة للضغط في الملف.';
    } else if (job.allowLower) { label = 'أقل من المعتاد — بموافقتك'; note = 'جودة JPEG ' + p.q + ' · ' + (p.resize === 'none' ? 'دون تصغير' : 'تصغير الصور'); }
    else { label = p.resize === 'none' ? 'عالية جداً' : 'عالية'; note = 'جودة JPEG ' + p.q + ' · ' + (p.resize === 'none' ? 'دون تصغير' : 'تصغير الصور'); }
  } else if (mode === 'structural') {
    label = 'نص قابل للبحث'; note = 'تنظيف بنيوي — النص يبقى قابلاً للبحث';
  } else {
    label = p.dpi >= 200 ? 'صور بجودة جيدة' : p.dpi >= 150 ? 'صور بجودة متوسطة' : 'صور بجودة منخفضة — بموافقتك';
    note = 'إعادة بناء عند ' + p.dpi + ' نقطة/بوصة · جودة ' + p.q;
  }
  const base = S.filename || 'file.pdf';
  const stem = base.replace(/\.pdf$/i, '');
  return {
    outputSize: size, sourceSize: src, savedPct: src ? Math.round((1 - size / src) * 100) : 0,
    targetBytes: target, missedTarget: !!missed, elapsedS: elapsed, qualityLabel: label, qualityNote: note,
    pages: pages, mode: mode, params: p, allowLowerUsed: !!job.allowLower, downloadName: stem + '_مضغوط.pdf',
  };
}

async function finalizePlan(job, plan, runRes) {
  const P_ = ensurePool(S.size);
  setProgress(85, 'تجميع الملف', 'تجميع الأجزاء — 0 من ' + runRes.units.length, 0, runRes.units.length, runRes.size);
  await sleep(0);
  const units = runRes.units;
  const bufs = [];
  for (const u of units) {
    const b = u.bytes;
    bufs.push(b.byteOffset === 0 && b.byteLength === b.buffer.byteLength ? b.buffer : b.slice().buffer);
  }
  try {
    const merged = await P_.run('merge', () => ({ payload: { units: bufs }, transfer: bufs }), {
      onEvent: (ev) => {
        if (ev.event === 'mergeProgress') {
          setProgress(85 + 10 * (ev.done / Math.max(1, ev.total)), 'تجميع الملف', 'تجميع الأجزاء — ' + ev.done + ' من ' + ev.total, ev.done, ev.total, runRes.size);
        }
      },
    });
    if (merged.canceled) throw canceledError();
    const outBytes = new Uint8Array(merged.bytes);
    if (merged.pages !== plan.expected_pages) throw new Error('عدد الصفحات في الناتج غير مطابق');
    setProgress(95, 'تجميع الملف', 'تم تجميع الأجزاء — ' + merged.pages + ' صفحة', units.length, units.length, outBytes.length);
    setProgress(96, 'حفظ الناتج', 'فحص الملف النهائي — يفتح؟ العدد مطابق؟ أول وآخر صفحة سليمة؟', 0, 1, outBytes.length);
    await sleep(0);
    if (cancelRequested) throw canceledError();
    const v = await verifyOutput(outBytes, merged.pages);
    if (cancelRequested) throw canceledError();
    if (!v.ok) throw new Error(v.error || 'تعذّر التحقق من الملف الناتج');
    setProgress(99, 'حفظ الناتج', 'الملف النهائي سليم', 1, 1, outBytes.length);
    return { bytes: outBytes, pages: merged.pages, size: outBytes.length, stats: runRes.stats || null };
  } catch (e) {
    // unit buffers were transferred; reload them from IDB for a later retry if needed
    throw e;
  }
}

async function finishJob(job, plan, outRes, missed) {
  const elapsed = elapsedSec();
  stopSegment(job);
  const result = buildResult(job, plan, outRes.size, outRes.pages, elapsed, missed, outRes.stats);
  const blob = new Blob([outRes.bytes], { type: 'application/pdf' });
  resetOutput();
  outUrl = URL.createObjectURL(blob);
  outBlob = blob;
  outName = result.downloadName;
  S.hasOutput = true;
  S.result = result;
  S.error = null;
  try { await store.filePut('out:' + S.id, blob); } catch (e) { S.storageWarn = true; }
  S.progress = { percent: 100, stage: 'تم', detail: 'الملف جاهز', done: outRes.pages, total: outRes.pages, estSize: outRes.size, attempt: job.attempt, updatedAt: Date.now() };
  S.status = 'done';
  background = false;
  await store.deleteWork(S.id).catch(() => {});
  memUnits.clear();
  if (pool) pool.clear();
  destroyPdfProxy();
  persist(true);
}

async function failJob(e) {
  if (e && e.canceled) { await markPaused(); return; }
  stopSegment(S.job);
  const msg = humanError(e);
  S.status = 'failed';
  S.error = msg;
  S.progress = Object.assign({}, S.progress, { stage: 'تعذّر الإتمام', detail: msg, updatedAt: Date.now() });
  background = false;
  if (pool) pool.clear();
  destroyPdfProxy();
  persist(true);
}

async function markPaused() {
  stopSegment(S.job);
  if (pool) pool.clear();
  destroyPdfProxy();
  S.status = 'paused';
  const pct = Math.round(Number((S.progress || {}).percent) || 0);
  S.progress = Object.assign({}, S.progress, { stage: 'توقف مؤقت', detail: 'توقفنا عند ' + pct + '%. نكمل من هناك، لا نبدأ من جديد.', updatedAt: Date.now() });
  background = false;
  persist(true);
}

async function setUnreachable(job, minSize, lastIdx, plan, chosenIdx, allowLowerAvail) {
  stopSegment(job);
  job.phase = 'unreachable'; job.minSize = minSize; job.lastIdx = lastIdx;
  if (plan !== undefined) { job.plan = plan; job.chosenIdx = chosenIdx; }
  S.status = 'unreachable'; S.minSize = minSize; S.allowLowerAvail = !!allowLowerAvail;
  S.progress = Object.assign({}, S.progress, { stage: 'أقل حجم ممكن', detail: 'أقل حجم ممكن: ' + fmtMB(minSize) + ' ميجا', estSize: minSize, updatedAt: Date.now() });
  background = false;
  if (pool) pool.clear();
  destroyPdfProxy();
  persist(true);
}

async function setNeedsConsent(job, size) {
  stopSegment(job);
  job.phase = 'structural_done'; job.structuralSize = size;
  S.status = 'needs_consent'; S.consentSize = size;
  S.progress = Object.assign({}, S.progress, { stage: 'بانتظار موافقتك', detail: 'الحجم بعد التنظيف والضغط البنيوي: ' + fmtMB(size) + ' ميجا', estSize: size, updatedAt: Date.now() });
  background = false;
  if (pool) pool.clear();
  destroyPdfProxy();
  persist(true);
}

// ------------------------------------------------------------------ paths
async function runImagesPath(job, inv, eff) {
  const ladder = core.yesLadder(job.qualityLevel, !!job.allowLower, inv.max_dpi);
  const sample = core.chooseSamplePages(eff);
  const target = job.targetBytes;
  for (;;) {
    if (cancelRequested) throw canceledError();
    let plan = job.plan, idx = job.chosenIdx, saveJob = false;
    if (plan && plan.mode !== 'images') plan = null;
    if (!plan) {
      if (job.acceptMin) idx = ladder.length - 1;
      else {
        const r = await chooseCandidate(job, 'images', ladder, sample, eff);
        if (r.idx === null) {
          await setUnreachable(job, r.est, r.lastIdx, null, null, !job.allowLower);
          return;
        }
        idx = r.idx;
      }
      plan = buildPlan(job, 'images', ladder[idx], eff);
      job.plan = plan; job.chosenIdx = idx; job.phase = 'compress';
      persist(true);
    }
    if (job.chosenIdx == null) idx = idx == null ? 0 : idx; else idx = job.chosenIdx;
    const runRes = await runPlan(plan);
    const actual = runRes.size;
    if (actual <= target || job.acceptMin) {
      const out = await finalizePlan(job, plan, runRes);
      await finishJob(job, plan, out, actual > target);
      return;
    }
    const nxt = idx + 1;
    if (nxt >= ladder.length) {
      await setUnreachable(job, actual, idx, plan, idx, !job.allowLower);
      return;
    }
    const newPlan = buildPlan(job, 'images', ladder[nxt], eff);
    job.plan = newPlan; job.chosenIdx = nxt;
    persist(true);
  }
}

async function runTextPath(job, inv, eff) {
  const ladder = core.rasterLadder();
  const sample = core.chooseSamplePages(eff);
  const target = job.targetBytes;
  for (;;) {
    if (cancelRequested) throw canceledError();
    const phase = job.phase || 'init';
    let plan = job.plan;

    if (phase === 'init' || phase === 'structural') {
      if (!plan || plan.mode !== 'structural') {
        plan = buildPlan(job, 'structural', { q: 0 }, eff);
        job.plan = plan; job.phase = 'structural'; job.chosenIdx = null;
        persist(true);
      }
      const runRes = await runPlan(plan);
      const actual = runRes.size;
      if (actual <= target) {
        const out = await finalizePlan(job, plan, runRes);
        await finishJob(job, plan, out, false);
        return;
      }
      if (!job.rebuildConsent) {
        job.phase = 'structural_done'; job.structuralSize = actual;
        await setNeedsConsent(job, actual);
        return;
      }
      job.plan = null; job.chosenIdx = null; job.phase = 'raster';
      persist(true);
      continue;
    }

    if (phase === 'structural_done') {
      if (!job.rebuildConsent) {
        await setNeedsConsent(job, job.structuralSize || 0);
        return;
      }
      job.plan = null; job.chosenIdx = null; job.phase = 'raster';
      persist(true);
      continue;
    }

    // raster phase (or resuming an unreachable raster plan)
    if (!plan || plan.mode !== 'raster') {
      let idx;
      if (job.acceptMin && phase === 'unreachable') idx = ladder.length - 1;
      else if (job.acceptMin && job.chosenIdx != null && phase === 'raster') idx = job.chosenIdx;
      else if (job.acceptMin && job.lastIdx != null) idx = job.lastIdx;
      else {
        const r = await chooseCandidate(job, 'raster', ladder, sample, eff);
        if (r.idx === null) {
          job.lastIdx = r.lastIdx; job.phase = 'unreachable';
          await setUnreachable(job, r.est, r.lastIdx, null, null, false);
          return;
        }
        idx = r.idx;
      }
      plan = buildPlan(job, 'raster', ladder[idx], eff);
      job.plan = plan; job.chosenIdx = idx; job.phase = 'raster';
      persist(true);
    }
    const idx = job.chosenIdx != null ? job.chosenIdx : 0;
    const runRes = await runPlan(plan);
    const actual = runRes.size;
    if (actual <= target || job.acceptMin) {
      const out = await finalizePlan(job, plan, runRes);
      await finishJob(job, plan, out, actual > target);
      return;
    }
    const nxt = idx + 1;
    if (nxt >= ladder.length) {
      await setUnreachable(job, actual, idx, plan, idx, false);
      return;
    }
    const newPlan = buildPlan(job, 'raster', ladder[nxt], eff);
    job.plan = newPlan; job.chosenIdx = nxt;
    persist(true);
  }
}

async function runJobBody() {
  const job = S.job, inv = S.inventory;
  const eff = effPages(job);
  if (!eff.length) throw new Error('لا توجد صفحات متبقية بعد الحذف');
  job.attempt = (job.attempt || 0) + 1;
  setProgress(5, 'تحليل الملف', 'انتهى التحليل — ' + eff.length + ' صفحة، ' + (inv.total_images || 0) + ' صورة', eff.length, eff.length);
  if (job.answer === 'yes') await runImagesPath(job, inv, eff);
  else await runTextPath(job, inv, eff);
}

async function startJobRun() {
  if (running || !S || !S.job) return;
  const job = S.job;
  if (!(await ensureSrcBlob())) {
    await failJob(Object.assign(new Error('الملف الأصلي لم يعد متوفراً.'), { code: 'no-source' }));
    render();
    return;
  }
  running = true;
  cancelRequested = false;
  background = false;
  formOverride = false;
  formRenderKey = null;
  S.status = 'running';
  job.segmentStart = Date.now();
  render();
  persist(true);
  try {
    if (job.edits && job.edits.crop && !job.cropBoxes) {
      const sig = hashStr(JSON.stringify({ ex: job.edits.exclude || [], sz: S.size }));
      if (cropMemo && cropMemo.sig === sig) {
        job.cropBoxes = cropMemo.boxes;
      } else {
        const eff = effPages(job);
        setProgress(5, 'تحليل الملف', 'نحدّد هوامش الصفحات…', 0, eff.length);
        await sleep(0);
        const boxes = await computeCropBoxes(eff, (k, n) => {
          setProgress(5, 'تحليل الملف', 'نحدّد هوامش الصفحات — صفحة ' + k + ' من ' + n, k, n);
        });
        job.cropBoxes = boxes;
        cropMemo = { sig, boxes };
      }
      persist(true);
    }
    await runJobBody();
  } catch (e) {
    await failJob(e);
  } finally {
    running = false;
    if (S && S.job === job) stopSegment(job);
    if (S) { render(); persist(true); }
  }
}

// ------------------------------------------------------------------ actions
async function beginFresh() {
  if (!S || S.status === 'opening' || running) return;
  const total = S.pagesTotal || 0;
  const raw = $('target').value.trim();
  const v = raw === '' ? NaN : Number(raw);
  const ex = parsePages($('excludePages').value, total);
  const rot = parsePages($('rotatePages').value, total);
  if (ex.bad || rot.bad || !formAnswer || !isFinite(v) || v <= 0 || v * 1048576 >= S.size) { updateForm(); return; }
  const eff = [];
  const exSet = new Set(ex.list);
  for (let i = 0; i < total; i++) if (!exSet.has(i)) eff.push(i);
  if (!eff.length) { formError = 'لا توجد صفحات متبقية بعد الحذف.'; updateForm(); return; }
  const rotMap = {};
  rot.list.forEach((p) => { rotMap[String(p)] = Number($('rotateDeg').value); });
  const edits = { exclude: ex.list, rotate: rotMap, crop: $('cropBox').checked };
  const ql = Math.max(0, Math.min(3, Number($('quality').value) || 0));
  formError = '';
  await clearOutput();
  S.job = {
    id: uid(), attempt: 0, answer: formAnswer, targetBytes: Math.round(v * 1048576),
    edits: edits, qualityLevel: ql, allowLower: false, acceptMin: false, rebuildConsent: false,
    phase: 'init', plan: null, chosenIdx: null, lastIdx: null, elapsedBase: 0, segmentStart: null,
    cropBoxes: null, createdAt: Date.now(),
  };
  S.answer = formAnswer; S.targetMb = v; S.edits = edits; S.qualityLevel = ql;
  S.status = 'running'; background = false; formOverride = false; formRenderKey = null; banner = null;
  cancelRequested = false; memUnits.clear();
  S.progress = { percent: 0, stage: 'تحليل الملف', detail: 'نقرأ الملف ونعدّ الصفحات…', done: 0, total: eff.length, estSize: null, attempt: 0, updatedAt: Date.now() };
  await startJobRun();
}

async function continueFromPrompt(kind) {
  if (!S || !S.job || running) return;
  const job = S.job;
  if (kind === 'resume') {
    if (!(await ensureSrcBlob())) {
      S.status = 'failed'; S.error = 'الملف الأصلي لم يعد محفوظاً في المتصفح. ارفع الملف مرة أخرى.';
      persist(true); render();
      return;
    }
    await startJobRun();
    return;
  }
  const al = kind === 'allow_lower', am = kind === 'accept_min', rc = kind === 'rebuild_consent';
  const newAl = al && !job.allowLower;
  job.allowLower = !!(job.allowLower || al);
  job.acceptMin = !!(job.acceptMin || am);
  job.rebuildConsent = !!(job.rebuildConsent || rc);
  if (newAl) {
    job.plan = null; job.chosenIdx = null;
    if (job.answer === 'no') job.phase = job.rebuildConsent ? 'raster' : 'structural_done';
    else job.phase = 'compress';
  }
  if (job.phase === 'unreachable') job.phase = job.answer === 'no' ? 'raster' : 'compress';
  await startJobRun();
}

function cancelJob() {
  if (!S || S.status !== 'running') return;
  cancelRequested = true;
  if (pool) pool.cancelAll();
  if (!running) { markPaused().then(render); }
}

// ------------------------------------------------------------------ opening a file
async function pickFile(f) {
  dropErrMsg = '';
  renderDropError();
  if (!f || running) return;
  const isPdf = f.type === 'application/pdf' || /\.pdf$/i.test(f.name);
  if (!isPdf) { dropErrMsg = 'هذا الملف ليس PDF. اختر ملفاً بصيغة PDF.'; renderDropError(); return; }
  if (!f.size) { dropErrMsg = 'الملف فارغ. اختر ملفاً فيه صفحات.'; renderDropError(); return; }
  if (f.size > MAX_BYTES) { dropErrMsg = 'الحد الأقصى 500 ميجا. ملفك ' + fmtMB(f.size) + ' ميجا.'; renderDropError(); return; }

  if (S) await removeSession();
  resetPool();
  const id = uid();
  S = {
    id, filename: f.name, size: f.size, lastModified: f.lastModified || 0, pagesTotal: 0,
    inventory: null, status: 'opening', job: null,
    progress: { percent: 0, stage: 'تحليل الملف', detail: 'نقرأ الملف ونعدّ الصفحات والصور…', done: 0, total: 0, estSize: null, attempt: 0 },
    result: null, error: null, answer: null, targetMb: (f.size * 0.75) / 1048576,
    edits: { exclude: [], rotate: {}, crop: false }, qualityLevel: 3,
    createdAt: Date.now(), srcBlob: f, hasOutput: false, storageWarn: false,
    minSize: 0, consentSize: 0, allowLowerAvail: false,
  };
  fileObj = f; formAnswer = null; formOverride = false; formRenderKey = null; background = false;
  banner = null; formError = ''; memUnits.clear(); pilotMemo.clear(); cropMemo = null;
  $('drop').classList.add('busy');
  render();
  try {
    store.filePut('src:' + id, f).catch(() => { if (S) S.storageWarn = true; });
    const P_ = ensurePool(f.size);
    const buf = await f.arrayBuffer();
    const inv = await P_.run('analyze', (rec) => { rec.sessKey = id; return { payload: { key: id, bytes: buf }, transfer: [buf] }; }, {
      onEvent: (ev) => {
        if (!S || S.id !== id) return;
        if (ev.event === 'analyze') {
          S.pagesTotal = ev.total || S.pagesTotal;
          S.progress = { percent: ev.total ? Math.round((ev.done / ev.total) * 100) : 0, stage: 'تحليل الملف', detail: 'نقرأ الملف ونعدّ الصفحات والصور — صفحة ' + ev.done + ' من ' + ev.total, done: ev.done, total: ev.total, estSize: null, attempt: 0 };
          render();
        }
      },
    });
    $('drop').classList.remove('busy');
    if (!S || S.id !== id) return;
    if (!inv || !inv.pages) throw Object.assign(new Error('الملف بلا صفحات.'), { code: 'badpdf' });
    if (inv.pages > MAX_PAGES) {
      const msg = 'الحد الأقصى ' + MAX_PAGES + ' صفحة. ملفك ' + inv.pages + ' صفحة.';
      await removeSession();
      dropErrMsg = msg; renderDropError();
      return;
    }
    inv.source_size = f.size;
    S.pagesTotal = inv.pages;
    S.inventory = inv;
    S.status = 'ready';
    S.progress = null;
    persist(true);
    render();
  } catch (e) {
    $('drop').classList.remove('busy');
    const code = e && e.code;
    let msg = humanError(e);
    if (code === 'password') msg = 'الملف محمي بكلمة مرور. أزل الحماية ثم حاول مرة أخرى.';
    else if (code === 'badpdf') msg = 'تعذّر قراءة الملف. تأكد أنه ملف PDF سليم.';
    if (S && S.id === id) await removeSession();
    dropErrMsg = msg; renderDropError();
  }
}

// ------------------------------------------------------------------ events
function isMobileDevice() {
  return /Mobi|Android|iPhone|iPad|iPod/i.test(navigator.userAgent || '');
}

async function ensureShareUrl() {
  if (shareUrl) return shareUrl;
  if (!outBlob && outUrl) {
    try { const r = await fetch(outUrl); outBlob = await r.blob(); } catch (e) { outBlob = null; }
  }
  if (!outBlob) return null;
  const name = outName || (S && S.result && S.result.downloadName) || 'ملف_مضغوط.pdf';
  try {
    const res = await fetch('/api/share', {
      method: 'POST',
      body: outBlob,
      headers: { 'X-Filename': name, 'Content-Type': 'application/pdf' },
    });
    if (!res.ok) return null;
    const data = await res.json();
    if (data && data.url) {
      shareUrl = (data.url.startsWith('http') ? data.url : (location.origin + data.url));
      return shareUrl;
    }
  } catch (e) { /* ignore */ }
  return null;
}

function updateShareModalLinks(name, hosted) {
  const link = hosted || '';
  const text = encodeURIComponent('ملف PDF مضغوط: ' + name + (link ? ' ' + link : ''));
  const wa = $('shWhatsApp'), tg = $('shTelegram'), tw = $('shTwitter'), fb = $('shFacebook'), em = $('shEmail');
  if (wa) wa.href = link ? ('https://wa.me/?text=' + encodeURIComponent(link)) : ('https://wa.me/?text=' + text);
  if (tg) {
    tg.href = 'https://t.me/share/url?url=' + encodeURIComponent(link || '') + '&text=' + text;
    tg.onclick = (e) => {
      e.preventDefault();
      const appUrl = 'tg://msg_url?' + (link ? ('url=' + encodeURIComponent(link)) : ('text=' + text));
      const webUrl = 'https://t.me/share/url?' + (link ? ('url=' + encodeURIComponent(link)) : ('text=' + text));
      try { window.location.href = appUrl; } catch (err) { window.open(webUrl, '_blank', 'noopener'); return; }
      setTimeout(() => {
        if (document.visibilityState === 'visible') window.open(webUrl, '_blank', 'noopener');
      }, 700);
    };
  }
  if (tw) tw.href = 'https://twitter.com/intent/tweet?' + (link ? ('url=' + encodeURIComponent(link)) : ('text=' + text));
  if (fb) fb.href = 'https://www.facebook.com/sharer/sharer.php?' + (link ? ('u=' + encodeURIComponent(link)) : ('quote=' + text));
  if (em) em.href = 'mailto:?subject=' + encodeURIComponent('ملف PDF مضغوط') + '&body=' + (link ? encodeURIComponent(link) : text);
}

function openShareModal() { show('shareModal', true); }
function closeShareModal() { show('shareModal', false); }

async function shareFile(ev) {
  if (ev && ev.preventDefault) ev.preventDefault();
  if (!S || S.status !== 'done' || !outUrl) return;
  let blob = outBlob;
  if (!blob) {
    try { const r = await fetch(outUrl); blob = await r.blob(); } catch (e) { blob = null; }
  }
  if (!blob) return;
  const name = outName || (S.result && S.result.downloadName) || 'ملف_مضغوط.pdf';
  const file = new File([blob], name, { type: 'application/pdf' });
  const canShareFiles = !!(navigator.share && navigator.canShare && navigator.canShare({ files: [file] }));
  if (canShareFiles && isMobileDevice()) {
    try { await navigator.share({ files: [file], title: name, text: 'ملف PDF مضغوط' }); return; }
    catch (e) { /* cancelled or failed; fall through to modal */ }
  }
  const hosted = await ensureShareUrl();
  updateShareModalLinks(name, hosted);
  openShareModal();
}

function grabFile(kind, ev) {
  ev.preventDefault();
  if (!S || S.status !== 'done' || !outUrl) return;
  if (kind === 'download') {
    const a = document.createElement('a');
    a.href = outUrl;
    a.download = outName || (S.result && S.result.downloadName) || 'compressed.pdf';
    document.body.appendChild(a);
    a.click();
    a.remove();
  } else {
    window.open(outUrl, '_blank', 'noopener');
  }
}

function bind() {
  $('file').addEventListener('change', (e) => {
    const f = e.target.files && e.target.files[0];
    e.target.value = '';
    pickFile(f);
  });
  const drop = $('drop');
  ['dragenter', 'dragover'].forEach((ev) => {
    drop.addEventListener(ev, (e) => { e.preventDefault(); drop.classList.add('over'); });
  });
  ['dragleave', 'drop'].forEach((ev) => {
    drop.addEventListener(ev, (e) => { e.preventDefault(); drop.classList.remove('over'); });
  });
  drop.addEventListener('drop', (e) => {
    const f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
    pickFile(f);
  });

  $('remove').addEventListener('click', removeSession);
  $('resumeBtn').addEventListener('click', () => { if (banner && banner.act) banner.act(); });
  $('resumeBtn2').addEventListener('click', () => { if (banner && banner.act2) banner.act2(); });

  document.querySelectorAll('[data-img]').forEach((b) => {
    b.addEventListener('click', () => { formAnswer = b.dataset.img; updateForm(); });
  });
  document.querySelectorAll('[data-size]').forEach((b) => {
    b.addEventListener('click', () => { $('target').value = b.dataset.size; updateForm(); });
  });
  ['target', 'excludePages', 'rotatePages'].forEach((id) => {
    $(id).addEventListener('input', updateForm);
  });
  ['rotateDeg', 'cropBox', 'quality'].forEach((id) => {
    $(id).addEventListener('input', updateForm);
    $(id).addEventListener('change', updateForm);
  });
  $('editToggle').addEventListener('click', () => {
    const panel = $('editPanel');
    const open = panel.classList.contains('hide');
    show('editPanel', open);
    $('editToggle').setAttribute('aria-expanded', open ? 'true' : 'false');
    $('editToggle').textContent = open ? 'إخفاء خيارات التحرير ▴' : 'خيارات التحرير قبل الضغط ▾';
  });
  $('go').addEventListener('click', beginFresh);

  $('cancelBtn').addEventListener('click', cancelJob);
  $('bgBtn').addEventListener('click', () => { background = true; render(); });
  $('bgShow').addEventListener('click', () => { background = false; render(); });
  $('resumePausedBtn').addEventListener('click', () => { continueFromPrompt('resume'); });
  $('pausedRemove').addEventListener('click', removeSession);

  $('btnAcceptMin').addEventListener('click', () => { continueFromPrompt('accept_min'); });
  $('btnAllowLower').addEventListener('click', () => { continueFromPrompt('allow_lower'); });
  $('btnChangeTarget').addEventListener('click', () => { formOverride = true; render(); });
  $('btnConsent').addEventListener('click', () => { continueFromPrompt('rebuild_consent'); });
  $('btnConsentChange').addEventListener('click', () => { formOverride = true; render(); });
  $('btnRetryNew').addEventListener('click', removeSession);
  $('retrySize').addEventListener('click', () => { formOverride = true; render(); });
  $('dlLink').addEventListener('click', (e) => grabFile('download', e));
  $('pvLink').addEventListener('click', (e) => grabFile('preview', e));
  $('shareBtn').addEventListener('click', (e) => shareFile(e));
  const outNameInput = $('outName');
  if (outNameInput) {
    outNameInput.addEventListener('input', () => {
      let v = outNameInput.value.trim();
      if (!v) return;
      if (!/\.pdf$/i.test(v)) v = v + '.pdf';
      outName = v;
      if (S && S.result) S.result.downloadName = v;
      $('resName').textContent = 'اسم الملف: ' + v;
      persist(false);
    });
  }
  const shDownload = $('shDownload');
  if (shDownload) {
    shDownload.addEventListener('click', () => {
      const a = document.createElement('a');
      a.href = outUrl;
      a.download = outName || (S && S.result && S.result.downloadName) || 'ملف_مضغوط.pdf';
      document.body.appendChild(a); a.click(); a.remove();
    });
  }
  const shareModal = $('shareModal');
  if (shareModal) {
    shareModal.addEventListener('click', (e) => { if (e.target === shareModal) closeShareModal(); });
  }
  const shareModalClose = $('shareModalClose');
  if (shareModalClose) shareModalClose.addEventListener('click', closeShareModal);

  window.addEventListener('beforeunload', (e) => {
    if (S && S.status === 'running') { e.preventDefault(); e.returnValue = ''; }
  });
}

// ------------------------------------------------------------------ startup
async function restoreSession() {
  let meta = null;
  try { meta = await store.metaGet(); } catch (e) { meta = null; }
  if (!meta || !meta.id) { render(); return; }
  if (meta.expiresAt && Date.now() > meta.expiresAt) {
    await store.deleteSession(meta.id).catch(() => {});
    await store.metaDelete().catch(() => {});
    banner = { text: 'انتهت صلاحية العملية السابقة بعد 24 ساعة. ارفع الملف مرة أخرى.', btn: 'حسناً', act: () => { banner = null; render(); } };
    render();
    return;
  }
  S = {
    id: meta.id, filename: meta.filename, size: meta.size, lastModified: meta.lastModified || 0,
    pagesTotal: meta.pagesTotal || 0, inventory: meta.inventory || null, status: meta.status || 'ready',
    job: meta.job || null, progress: meta.progress || {}, result: meta.result || null, error: meta.error || null,
    answer: meta.answer != null ? meta.answer : null, targetMb: meta.targetMb != null ? meta.targetMb : (meta.size ? (meta.size * 0.75) / 1048576 : 100),
    edits: meta.edits || { exclude: [], rotate: {}, crop: false }, qualityLevel: meta.qualityLevel != null ? meta.qualityLevel : 3,
    createdAt: meta.createdAt || Date.now(), srcBlob: null, hasOutput: !!meta.resultHasOutput, storageWarn: false,
    minSize: meta.minSize || 0, consentSize: meta.consentSize || 0, allowLowerAvail: !!meta.allowLowerAvail,
  };
  if (S.status === 'running') {
    S.status = 'paused';
    const pct = Math.round(Number((S.progress || {}).percent) || 0);
    S.progress = Object.assign({}, S.progress, { stage: 'توقف مؤقت', detail: 'توقفنا عند ' + pct + '%. نكمل من هناك، لا نبدأ من جديد.' });
    if (S.job) S.job.segmentStart = null;
  }
  if (S.status === 'done') {
    const blob = await store.fileGet('out:' + S.id).catch(() => null);
    if (blob) {
      if (outUrl) { try { URL.revokeObjectURL(outUrl); } catch (e) { /* ignore */ } }
      outUrl = URL.createObjectURL(blob);
      outBlob = blob;
      outName = (S.result && S.result.downloadName) || 'ملف_مضغوط.pdf';
      S.hasOutput = true;
    } else {
      S.status = 'failed';
      S.error = 'الملف الناتج غير محفوظ في المتصفح. ارفع الملف وأعد الضغط.';
      S.result = null;
    }
  }
  formRenderKey = null;
  render();
}

bind();
render();
restoreSession().catch(() => { render(); });
setInterval(() => { if (S && S.status === 'running') { paintProgress(); } }, 500);
