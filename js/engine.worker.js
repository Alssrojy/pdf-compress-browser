// Engine worker: PDF parsing, image rewriting, merging and JPEG encoding run here,
// off the main thread, so the page stays responsive.
import * as core from './core.js';
import { initJpeg, encodeRgba } from './jpeg.js';

const ENC_WASM_URL = new URL('../vendor/jsquash/codec/enc/mozjpeg_enc.wasm', import.meta.url);
const DEC_WASM_URL = new URL('../vendor/jsquash/codec/dec/mozjpeg_dec.wasm', import.meta.url);
let codecsPromise = null;

function ensureCodecs() {
  if (!codecsPromise) {
    codecsPromise = (async () => {
      const [enc, dec] = await Promise.all([
        fetch(ENC_WASM_URL).then((r) => { if (!r.ok) throw new Error('wasm'); return r.arrayBuffer(); }),
        fetch(DEC_WASM_URL).then((r) => { if (!r.ok) throw new Error('wasm'); return r.arrayBuffer(); }),
      ]);
      await initJpeg(enc, dec);
    })();
  }
  return codecsPromise;
}

let cancelFlag = false;
let docCache = { key: null, bytes: null, doc: null };

function post(msg, transfer) {
  self.postMessage(msg, transfer || []);
}

async function ensureDoc(key, bytesBuf) {
  if (bytesBuf) {
    docCache = { key, bytes: new Uint8Array(bytesBuf), doc: null };
  }
  if (docCache.key !== key || !docCache.bytes) {
    const err = new Error('need-source');
    err.code = 'need-source';
    throw err;
  }
  if (!docCache.doc) {
    docCache.doc = await core.loadPdf(docCache.bytes);
  }
  return docCache.doc;
}

async function handleTask(msg) {
  const { id, type, payload } = msg;
  cancelFlag = false;
  try {
    if (type === 'clear') {
      docCache = { key: null, bytes: null, doc: null };
      post({ id, ok: true, result: { cleared: true } });
      return;
    }
    if (type === 'encode') {
      await ensureCodecs();
      const rgba = new Uint8ClampedArray(payload.rgba);
      const jpeg = await encodeRgba(rgba, payload.w, payload.h, { q: payload.q, sub: payload.sub, gray: false });
      const out = jpeg.byteOffset === 0 && jpeg.byteLength === jpeg.buffer.byteLength ? jpeg : jpeg.slice();
      post({ id, ok: true, result: { jpeg: out.buffer, w: payload.w, h: payload.h } }, [out.buffer]);
      return;
    }
    if (type === 'analyze') {
      const doc = await ensureDoc(payload.key, payload.bytes);
      const inv = await core.analyzeDoc(doc, (done, total) => post({ event: 'analyze', id, done, total }), payload.bytes ? payload.bytes.byteLength : 0);
      post({ id, ok: true, result: inv });
      return;
    }
    if (type === 'unit' || type === 'measure') {
      const doc = await ensureDoc(payload.key, payload.bytes);
      await ensureCodecs();
      let imagesDone = 0;
      const counts = payload.counts || null;
      const res = await core.buildUnit(doc, {
        pages: payload.pages,
        mode: payload.mode,
        params: payload.params,
        edits: payload.edits || {},
        cropBoxes: payload.cropBoxes || null,
        isCanceled: () => cancelFlag,
        onPageDone: (pi) => {
          if (type !== 'unit') return;
          if (counts && counts[pi] != null) imagesDone += counts[pi];
          post({ event: 'unitProgress', id, pagesDone: pi + 1, imagesDone });
        },
      });
      if (type === 'measure') {
        post({ id, ok: true, result: { size: res.bytes.length } });
      } else {
        const out = res.bytes.byteOffset === 0 && res.bytes.byteLength === res.bytes.buffer.byteLength ? res.bytes : res.bytes.slice();
        post({ id, ok: true, result: { bytes: out.buffer, stats: res.stats } }, [out.buffer]);
      }
      return;
    }
    if (type === 'merge') {
      const units = payload.units.map((b) => new Uint8Array(b));
      const res = await core.mergeUnits(units, (done, total) => post({ event: 'mergeProgress', id, done, total }), () => cancelFlag);
      const out = res.bytes;
      post({ id, ok: true, result: { bytes: out.buffer, pages: res.pages } }, [out.buffer]);
      return;
    }
    if (type === 'assembleRaster') {
      await ensureCodecs();
      const pages = payload.pages.map((p) => ({ jpeg: new Uint8Array(p.jpeg), ptsW: p.ptsW, ptsH: p.ptsH }));
      const res = await core.assembleRasterPages(pages);
      post({ id, ok: true, result: { bytes: res.bytes.buffer } }, [res.bytes.buffer]);
      return;
    }
    throw new Error('unknown-task');
  } catch (e) {
    if (e && e.canceled) {
      post({ id, ok: true, result: { canceled: true } });
    } else {
      post({ id, ok: false, error: { message: (e && e.message) || String(e), code: (e && e.code) || null } });
    }
  }
}

self.onmessage = (e) => {
  const msg = e.data;
  if (!msg) return;
  if (msg.cmd === 'cancel') { cancelFlag = true; return; }
  if (msg.cmd === 'clear') { docCache = { key: null, bytes: null, doc: null }; cancelFlag = false; return; }
  if (msg.id != null && msg.type) { handleTask(msg); }
};
