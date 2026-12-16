// Core PDF engine: runs inside a Web Worker (and under Node for tests).
// - Scans a PDF: pages, placed images, effective DPI, colour/gray.
// - Rewrites images with strict quality rules (>=150 DPI floor, JPEG q>=80, 4:4:4),
//   an SSIM guard, and resumable page-range units.
// - Structural cleanup for text PDFs (keeps text searchable).
// - Assembles raster (image-only) pages and merges units.
import * as P from '../vendor/pdf-lib.esm.min.js';
import { unzlibSync, zlibSync, inflateSync } from '../vendor/fflate.js';
import { encodeRgba, decodeJpegBytes, jpegComponents } from './jpeg.js';

const { PDFDocument, PDFName, PDFNumber, PDFDict, PDFRawStream, PDFRef, PDFArray, PDFStream, PDFBool, PDFNull, decodePDFRawStream, degrees } = P;

export const TINY_SIDE = 48;
export const TINY_AREA = 12000;
export const SSIM_FLOOR = 0.97;
export const SLIDER_FLOORS = [92, 88, 84, 80];

const N = (s) => PDFName.of(s);
const CANCELED = { canceled: true };

function canceledError() { const e = new Error('canceled'); e.canceled = true; return e; }

function yieldToLoop() { return new Promise((r) => setTimeout(r, 0)); }

// ---------------------------------------------------------------------------
// Ladders & unit split (ported from the original engine)
// ---------------------------------------------------------------------------

export function yesLadder(qualityLevel, allowLower, maxDpi) {
  let ql = Number.isFinite(Number(qualityLevel)) ? Math.trunc(Number(qualityLevel)) : 3;
  ql = Math.max(0, Math.min(SLIDER_FLOORS.length - 1, ql));
  const qFloor = SLIDER_FLOORS[ql];
  const qs = Array.from(new Set([92, 88, 84, 80].filter((q) => q >= qFloor).concat([qFloor]))).sort((a, b) => b - a);
  const ladder = qs.map((q) => ({ resize: 'none', q, sub: 0 }));
  const top = Math.max(150, Math.min(Number(maxDpi) || 150, 1200));
  let k = 1;
  while (top * Math.pow(0.9, k) >= 150 && k <= 30) {
    ladder.push({ resize: 'scale', scale: Math.round(Math.pow(0.9, k) * 10000) / 10000, dpi_floor: 150, q: qFloor, sub: 0 });
    k++;
  }
  if (top > 150) {
    ladder.push({ resize: 'scale', scale: Math.round(Math.pow(0.9, k) * 10000) / 10000, dpi_floor: 150, q: qFloor, sub: 0 });
  }
  if (allowLower) {
    let cap = 150;
    for (;;) {
      cap = Math.round(cap * 0.9 * 10) / 10;
      if (cap < 72) break;
      ladder.push({ resize: 'cap', dpi_cap: cap, q: qFloor, sub: 0 });
    }
    for (const q of [76, 72, 68, 64, 60]) {
      if (q < qFloor) ladder.push({ resize: 'cap', dpi_cap: 72, q, sub: 0 });
    }
  }
  return ladder;
}

export function rasterLadder() {
  const lad = [
    { dpi: 200, q: 75, sub: 2 },
    { dpi: 200, q: 68, sub: 2 },
    { dpi: 200, q: 60, sub: 2 },
    { dpi: 180, q: 60, sub: 2 },
    { dpi: 165, q: 60, sub: 2 },
    { dpi: 150, q: 60, sub: 2 },
  ];
  for (const dpi of [135, 120, 108, 96, 84, 72]) lad.push({ dpi, q: 60, sub: 2 });
  for (const q of [55, 50, 45, 40]) lad.push({ dpi: 72, q, sub: 2 });
  return lad;
}

export function chooseSamplePages(eff) {
  const n = eff.length;
  if (n <= 4) return eff.slice();
  const positions = Array.from(new Set([Math.floor(n * 0.12), Math.floor(n / 2), Math.floor(n * 0.88)])).sort((a, b) => a - b);
  const out = [];
  for (const k of positions) {
    const p = eff[Math.min(n - 1, Math.max(0, k))];
    if (!out.includes(p)) out.push(p);
  }
  return out;
}

export function splitUnits(eff, pageInfo, targetUnits) {
  const n = eff.length;
  if (!n) return [];
  const tu = Math.max(1, Math.min(n, targetUnits || 1));
  if (n <= Math.max(1, tu) || n <= 3) return eff.map((p) => [p]);
  const costs = eff.map((p) => {
    const pi = pageInfo[p] || {};
    return 1.0 + (pi.img_bytes || 0) / 300000.0 + (pi.img_count || 0) * 0.5;
  });
  const total = costs.reduce((a, b) => a + b, 0);
  const per = total / tu;
  const units = [];
  let cur = [];
  let acc = 0;
  for (let i = 0; i < n; i++) {
    const p = eff[i];
    const c = costs[i];
    if (cur.length && acc + c > per * 1.15 && units.length < tu - 1) {
      units.push(cur);
      cur = [];
      acc = 0;
    }
    cur.push(p);
    acc += c;
  }
  if (cur.length) units.push(cur);
  return units;
}

// ---------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------

function res(ctx, o) {
  let guard = 0;
  while (o instanceof PDFRef && guard++ < 16) o = ctx.lookup(o);
  return o;
}

function numOf(ctx, dict, name, def) {
  try {
    const v = dict.lookup(N(name));
    return v instanceof PDFNumber ? v.asNumber() : def;
  } catch (e) { return def; }
}

function dictStr(ctx, dict, name) {
  try {
    const v = dict.lookup(N(name));
    return v instanceof PDFName ? v.asString() : '';
  } catch (e) { return ''; }
}

function matMul(m1, m2) {
  const [a1, b1, c1, d1, e1, f1] = m1;
  const [a2, b2, c2, d2, e2, f2] = m2;
  return [
    a1 * a2 + b1 * c2, a1 * b2 + b1 * d2,
    c1 * a2 + d1 * c2, c1 * b2 + d1 * d2,
    e1 * a2 + f1 * c2 + e2, e1 * b2 + f1 * d2 + f2,
  ];
}

function matApply(m, x, y) {
  return [m[0] * x + m[2] * y + m[4], m[1] * x + m[3] * y + m[5]];
}

function filtersOf(ctx, dict) {
  const f = res(ctx, dict.lookup(N('Filter')));
  let parms = res(ctx, dict.lookup(N('DecodeParms')));
  if (!parms) parms = res(ctx, dict.lookup(N('DP')));
  const out = [];
  if (f instanceof PDFName) {
    out.push({ name: f.asString(), parms: parms instanceof PDFDict ? parms : null });
  } else if (f instanceof PDFArray) {
    for (let i = 0; i < f.size(); i++) {
      const nm = res(ctx, f.get(i));
      const pm = parms instanceof PDFArray ? res(ctx, parms.get(i)) : null;
      out.push({ name: nm instanceof PDFName ? nm.asString() : '', parms: pm instanceof PDFDict ? pm : null });
    }
  }
  return out;
}

function asciiHexDecode(data) {
  const out = [];
  let hi = -1;
  for (let i = 0; i < data.length; i++) {
    const c = data[i];
    if (c === 62) break; // '>'
    let v = -1;
    if (c >= 48 && c <= 57) v = c - 48;
    else if (c >= 65 && c <= 70) v = c - 55;
    else if (c >= 97 && c <= 102) v = c - 87;
    if (v < 0) continue;
    if (hi < 0) hi = v;
    else { out.push((hi << 4) | v); hi = -1; }
  }
  if (hi >= 0) out.push(hi << 4);
  return new Uint8Array(out);
}

function ascii85Decode(data) {
  const out = [];
  const grp = [];
  for (let i = 0; i < data.length; i++) {
    const c = data[i];
    if (c === 126) break; // '~>'
    if (c <= 32) continue;
    if (c === 122 && grp.length === 0) { out.push(0, 0, 0, 0); continue; } // 'z'
    if (c < 33 || c > 117) continue;
    grp.push(c - 33);
    if (grp.length === 5) {
      let v = 0;
      for (const g of grp) v = v * 85 + g;
      out.push((v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255);
      grp.length = 0;
    }
  }
  if (grp.length) {
    const n = grp.length;
    for (let i = n; i < 5; i++) grp.push(84);
    let v = 0;
    for (const g of grp) v = v * 85 + g;
    const bytes = [(v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255];
    for (let i = 0; i < n - 1; i++) out.push(bytes[i]);
  }
  return new Uint8Array(out);
}

function runLengthDecode(data) {
  const out = [];
  let i = 0;
  while (i < data.length) {
    const len = data[i++];
    if (len === 128) break;
    if (len < 128) { for (let k = 0; k <= len && i < data.length; k++) out.push(data[i++]); }
    else { const b = data[i++]; for (let k = 0; k < 257 - len; k++) out.push(b); }
  }
  return new Uint8Array(out);
}

function applyPredictor(raw, ctx, parms, defs) {
  if (!parms) return raw;
  const predictor = numOf(ctx, parms, 'Predictor', 1);
  if (predictor <= 1) return raw;
  const colors = numOf(ctx, parms, 'Colors', defs.colors || 1);
  const bpc = numOf(ctx, parms, 'BitsPerComponent', defs.bpc || 8);
  const columns = numOf(ctx, parms, 'Columns', defs.columns || 1);
  if (bpc !== 8 || colors < 1 || columns < 1) return raw;
  const rowLen = columns * colors;
  const bpp = colors;
  if (predictor === 2) {
    const out = raw.slice();
    const rows = Math.floor(out.length / rowLen);
    for (let r = 0; r < rows; r++) {
      const off = r * rowLen;
      for (let i = bpp; i < rowLen; i++) out[off + i] = (out[off + i] + out[off + i - bpp]) & 255;
    }
    return out;
  }
  if (predictor >= 10) {
    const step = rowLen + 1;
    const rows = Math.floor(raw.length / step);
    const out = new Uint8Array(rows * rowLen);
    for (let r = 0; r < rows; r++) {
      const ft = raw[r * step];
      const src = r * step + 1;
      const dst = r * rowLen;
      const prev = dst - rowLen;
      for (let i = 0; i < rowLen; i++) {
        const x = raw[src + i];
        const a = i >= bpp ? out[dst + i - bpp] : 0;
        const b = r > 0 ? out[prev + i] : 0;
        const c = r > 0 && i >= bpp ? out[prev + i - bpp] : 0;
        let v = x;
        if (ft === 1) v = x + a;
        else if (ft === 2) v = x + b;
        else if (ft === 3) v = x + ((a + b) >> 1);
        else if (ft === 4) {
          const p0 = a + b - c;
          const pa = Math.abs(p0 - a);
          const pb = Math.abs(p0 - b);
          const pc = Math.abs(p0 - c);
          v = x + (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
        }
        out[dst + i] = v & 255;
      }
    }
    return out;
  }
  return raw;
}

function applyFilterStep(ctx, data, f, defs) {
  switch (f.name) {
    case '/FlateDecode': case '/Fl': {
      let d;
      try { d = unzlibSync(data); } catch (e) {
        try { d = inflateSync(data); } catch (e2) { return null; }
      }
      return applyPredictor(d, ctx, f.parms, defs);
    }
    case '/ASCIIHexDecode': case '/AHx': return asciiHexDecode(data);
    case '/ASCII85Decode': case '/A85': return ascii85Decode(data);
    case '/RunLengthDecode': case '/RL': return runLengthDecode(data);
    default: return null;
  }
}

function decodeContentStream(ctx, stream) {
  let data = stream.contents;
  const filters = filtersOf(ctx, stream.dict);
  for (const f of filters) {
    if (f.name === '/DCTDecode' || f.name === '/DCT' || f.name === '/JPXDecode' || f.name === '/JBIG2Decode' || f.name === '/CCITTFaxDecode') return null;
    const d = applyFilterStep(ctx, data, f, { colors: 1, bpc: 8, columns: 1 });
    if (!d) return null;
    data = d;
  }
  return data;
}

function pageContentBytes(ctx, page) {
  let contents;
  try { contents = page.node.Contents(); } catch (e) { contents = null; }
  if (!contents) return null;
  const parts = [];
  const visit = (obj, depth) => {
    if (!obj || depth > 4) return;
    obj = res(ctx, obj);
    if (obj instanceof PDFRawStream) {
      const b = decodeContentStream(ctx, obj);
      if (b && b.length) parts.push(b);
    } else if (obj instanceof PDFArray) {
      for (let i = 0; i < obj.size(); i++) visit(obj.get(i), depth + 1);
    }
  };
  visit(contents, 0);
  if (!parts.length) return null;
  if (parts.length === 1) return parts[0];
  let total = 0;
  for (const p of parts) total += p.length + 1;
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) { out.set(p, off); off += p.length; out[off++] = 10; }
  return out;
}

// ---------------------------------------------------------------------------
// Content-stream interpreter: finds where each image XObject is drawn (CTM).
// ---------------------------------------------------------------------------

function isWs(c) { return c === 0 || c === 9 || c === 10 || c === 12 || c === 13 || c === 32; }
function isDelim(c) { return c === 0x28 || c === 0x29 || c === 0x3C || c === 0x3E || c === 0x5B || c === 0x5D || c === 0x7B || c === 0x7D || c === 0x2F || c === 0x25; }

function isNumToken(t) { return /^[+-]?(?:\d+\.?\d*|\.\d+)$/.test(t); }

function runContent(ctx, bytes, resources, ctm0, placements, depth) {
  const n = bytes.length;
  let i = 0;
  let stack = [];
  let ctm = ctm0.slice();
  const gstack = [];
  while (i < n) {
    const c = bytes[i];
    if (isWs(c)) { i++; continue; }
    if (c === 37) { while (i < n && bytes[i] !== 10 && bytes[i] !== 13) i++; continue; }
    if (c === 47) { // name
      let j = i + 1;
      let s = '';
      while (j < n && !isWs(bytes[j]) && !isDelim(bytes[j])) {
        if (bytes[j] === 35 && j + 2 < n) {
          const hv = parseInt(String.fromCharCode(bytes[j + 1], bytes[j + 2]), 16);
          if (!isNaN(hv)) { s += String.fromCharCode(hv); j += 3; continue; }
        }
        s += String.fromCharCode(bytes[j]);
        j++;
      }
      stack.push({ name: s });
      i = j;
      continue;
    }
    if (c === 40) { // ( literal string
      let d = 1;
      i++;
      while (i < n && d > 0) {
        const ch = bytes[i];
        if (ch === 92) { i += 2; continue; }
        if (ch === 40) d++;
        else if (ch === 41) d--;
        i++;
      }
      stack.push(null);
      continue;
    }
    if (c === 60) { // < hex string or << dict
      if (i + 1 < n && bytes[i + 1] === 60) {
        let d = 1;
        i += 2;
        while (i < n && d > 0) {
          if (bytes[i] === 60 && bytes[i + 1] === 60) { d++; i += 2; }
          else if (bytes[i] === 62 && bytes[i + 1] === 62) { d--; i += 2; }
          else if (bytes[i] === 40) {
            let pd = 1;
            i++;
            while (i < n && pd > 0) {
              if (bytes[i] === 92) { i += 2; continue; }
              if (bytes[i] === 40) pd++;
              else if (bytes[i] === 41) pd--;
              i++;
            }
          } else i++;
        }
        stack.push(null);
        continue;
      }
      i++;
      while (i < n && bytes[i] !== 62) i++;
      i++;
      stack.push(null);
      continue;
    }
    if (c === 91) { stack.push(null); i++; continue; } // [
    if (c === 93) { stack.push(null); i++; continue; } // ]
    if (c === 123 || c === 125) { i++; continue; }
    let j = i;
    while (j < n && !isWs(bytes[j]) && !isDelim(bytes[j])) j++;
    if (j === i) { i++; continue; }
    let tok = '';
    for (let k = i; k < j; k++) tok += String.fromCharCode(bytes[k]);
    i = j;
    if (isNumToken(tok)) { stack.push(parseFloat(tok)); continue; }
    if (tok === 'q') { gstack.push(ctm.slice()); stack = []; continue; }
    if (tok === 'Q') { if (gstack.length) ctm = gstack.pop(); stack = []; continue; }
    if (tok === 'cm') {
      if (stack.length >= 6) {
        const m = stack.slice(-6).map((v) => (typeof v === 'number' && isFinite(v) ? v : 0));
        ctm = matMul(m, ctm);
      }
      stack = [];
      continue;
    }
    if (tok === 'Do') {
      const op = stack.length ? stack[stack.length - 1] : null;
      stack = [];
      if (op && op.name) handleXObject(ctx, op.name, resources, ctm, placements, depth);
      continue;
    }
    if (tok === 'BI') {
      // inline image: skip to ID then to EI
      let k = i;
      while (k + 1 < n && !(bytes[k] === 73 && bytes[k + 1] === 68 && (k + 2 >= n || isWs(bytes[k + 2])))) k++;
      k += 2;
      while (k + 1 < n) {
        if (bytes[k] === 69 && bytes[k + 1] === 73 && isWs(bytes[k - 1]) && (k + 2 >= n || isWs(bytes[k + 2]) || isDelim(bytes[k + 2]))) { k += 2; break; }
        k++;
      }
      i = k;
      stack = [];
      continue;
    }
    // any other operator: ignore operands
    stack = [];
  }
}

function handleXObject(ctx, name, resources, ctm, placements, depth) {
  let xo;
  try { xo = resources.lookup(N('XObject')); } catch (e) { xo = null; }
  if (!(xo instanceof PDFDict)) return;
  const rawVal = xo.get(N(name));
  if (!(rawVal instanceof PDFRef)) return;
  let obj;
  try { obj = ctx.lookup(rawVal); } catch (e) { return; }
  if (!(obj instanceof PDFRawStream)) return;
  const st = dictStr(ctx, obj.dict, 'Subtype');
  if (st === '/Image') {
    const corners = [[0, 0], [1, 0], [0, 1], [1, 1]].map(([x, y]) => matApply(ctm, x, y));
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (const [px, py] of corners) {
      if (px < x0) x0 = px;
      if (py < y0) y0 = py;
      if (px > x1) x1 = px;
      if (py > y1) y1 = py;
    }
    if (!(x1 - x0 > 0.01 && y1 - y0 > 0.01)) return;
    const key = rawVal.toString();
    const cur = placements.get(key);
    if (!cur) placements.set(key, { ref: rawVal, x0, y0, x1, y1 });
    else {
      cur.x0 = Math.min(cur.x0, x0);
      cur.y0 = Math.min(cur.y0, y0);
      cur.x1 = Math.max(cur.x1, x1);
      cur.y1 = Math.max(cur.y1, y1);
    }
  } else if (st === '/Form' && depth < 5) {
    let m = [1, 0, 0, 1, 0, 0];
    try {
      const ma = res(ctx, obj.dict.lookup(N('Matrix')));
      if (ma instanceof PDFArray && ma.size() >= 6) {
        const vals = [];
        for (let k = 0; k < 6; k++) { const v = res(ctx, ma.get(k)); vals.push(v instanceof PDFNumber ? v.asNumber() : (k === 0 || k === 3 ? 1 : 0)); }
        m = vals;
      }
    } catch (e) { /* identity */ }
    const fctm = matMul(m, ctm);
    let fres = null;
    try { fres = res(ctx, obj.dict.lookup(N('Resources'))); } catch (e) { fres = null; }
    if (!(fres instanceof PDFDict)) fres = resources;
    const fb = decodeContentStream(ctx, obj);
    if (fb) runContent(ctx, fb, fres, fctm, placements, depth + 1);
  }
}

function pagePlacements(doc, page) {
  const ctx = doc.context;
  const placements = new Map();
  let resources = null;
  try { resources = page.node.Resources(); } catch (e) { resources = null; }
  if (!(resources instanceof PDFDict)) return placements;
  try {
    const xo = resources.lookup(N('XObject'));
    if (!(xo instanceof PDFDict)) return placements;
  } catch (e) { return placements; }
  const content = pageContentBytes(ctx, page);
  if (!content) return placements;
  try { runContent(ctx, content, resources, [1, 0, 0, 1, 0, 0], placements, 0); } catch (e) { /* best effort */ }
  return placements;
}

// ---------------------------------------------------------------------------
// Image decoding
// ---------------------------------------------------------------------------

function parseColorSpace(ctx, obj) {
  obj = res(ctx, obj);
  if (obj instanceof PDFName) {
    switch (obj.asString()) {
      case '/DeviceGray': case '/CalGray': case '/G': return { type: 'gray', n: 1, samples: 1 };
      case '/DeviceRGB': case '/CalRGB': case '/RGB': return { type: 'rgb', n: 3, samples: 3 };
      case '/DeviceCMYK': case '/CMYK': return { type: 'cmyk', n: 4, samples: 4 };
      default: return null;
    }
  }
  if (obj instanceof PDFArray) {
    const first = res(ctx, obj.get(0));
    const nm = first instanceof PDFName ? first.asString() : '';
    if (nm === '/ICCBased') {
      const st = res(ctx, obj.get(1));
      if (st instanceof PDFRawStream) {
        const nn = numOf(ctx, st.dict, 'N', 0);
        if (nn === 1) return { type: 'gray', n: 1, samples: 1 };
        if (nn === 4) return { type: 'cmyk', n: 4, samples: 4 };
      }
      return { type: 'rgb', n: 3, samples: 3 };
    }
    if (nm === '/CalRGB' || nm === '/RGB') return { type: 'rgb', n: 3, samples: 3 };
    if (nm === '/CalGray' || nm === '/G') return { type: 'gray', n: 1, samples: 1 };
    if (nm === '/Indexed' || nm === '/I') {
      const base = parseColorSpace(ctx, obj.get(1));
      if (!base || base.type === 'indexed' || base.type === 'cmyk') return null;
      const hv = res(ctx, obj.get(2));
      const hival = hv instanceof PDFNumber ? hv.asNumber() : 255;
      let lk = res(ctx, obj.get(3));
      let lookup = null;
      if (lk instanceof PDFRawStream) lookup = applyFilterStep(ctx, lk.contents, filtersOf(ctx, lk.dict)[0] || { name: '/FlateDecode' }, { colors: 1, bpc: 8, columns: 1 });
      else if (lk && typeof lk.asBytes === 'function') lookup = lk.asBytes();
      if (!lookup) return null;
      return { type: 'indexed', base, hival, lookup, n: base.n, samples: 1 };
    }
  }
  return null;
}

function expandToRGBA(ctx, raw, w, h, cs, dict) {
  const out = new Uint8ClampedArray(w * h * 4);
  for (let i = 3; i < out.length; i += 4) out[i] = 255;
  if (cs.type === 'indexed') {
    const need = w * h;
    if (raw.length < need) return null;
    const comps = cs.base.n;
    const lk = cs.lookup;
    const grayBase = cs.base.type === 'gray';
    const maxIdx = Math.max(0, Math.min(cs.hival, Math.floor(lk.length / comps) - 1));
    for (let i = 0, j = 0; i < need; i++, j += 4) {
      let idx = raw[i];
      if (idx > maxIdx) idx = maxIdx;
      const o = idx * comps;
      if (grayBase) { out[j] = lk[o]; out[j + 1] = lk[o]; out[j + 2] = lk[o]; }
      else { out[j] = lk[o]; out[j + 1] = lk[o + 1]; out[j + 2] = lk[o + 2]; }
    }
    return out;
  }
  const need = w * h * cs.n;
  if (raw.length < need) return null;
  let invert = false;
  const decArr = res(ctx, dict.lookup(N('Decode')));
  if (decArr instanceof PDFArray && decArr.size() >= cs.n * 2) {
    const a = res(ctx, decArr.get(0));
    const b = res(ctx, decArr.get(1));
    if (a instanceof PDFNumber && b instanceof PDFNumber && a.asNumber() > b.asNumber()) invert = true;
  }
  if (cs.type === 'gray') {
    for (let i = 0, j = 0; i < w * h; i++, j += 4) {
      let v = raw[i];
      if (invert) v = 255 - v;
      out[j] = v; out[j + 1] = v; out[j + 2] = v;
    }
  } else if (cs.type === 'rgb') {
    for (let i = 0, j = 0; i < w * h; i++, j += 4) {
      const o = i * 3;
      if (invert) { out[j] = 255 - raw[o]; out[j + 1] = 255 - raw[o + 1]; out[j + 2] = 255 - raw[o + 2]; }
      else { out[j] = raw[o]; out[j + 1] = raw[o + 1]; out[j + 2] = raw[o + 2]; }
    }
  } else if (cs.type === 'cmyk') {
    for (let i = 0, j = 0; i < w * h; i++, j += 4) {
      const o = i * 4;
      let c = raw[o], m = raw[o + 1], y = raw[o + 2], k = raw[o + 3];
      if (invert) { c = 255 - c; m = 255 - m; y = 255 - y; k = 255 - k; }
      out[j] = ((255 - c) * (255 - k)) / 255;
      out[j + 1] = ((255 - m) * (255 - k)) / 255;
      out[j + 2] = ((255 - y) * (255 - k)) / 255;
    }
  } else return null;
  return out;
}

async function nativeDecodeJpeg(bytes) {
  if (typeof createImageBitmap === 'undefined' || typeof OffscreenCanvas === 'undefined') return null;
  try {
    const bmp = await createImageBitmap(new Blob([bytes], { type: 'image/jpeg' }));
    const oc = new OffscreenCanvas(bmp.width, bmp.height);
    const cx = oc.getContext('2d', { willReadFrequently: true });
    cx.drawImage(bmp, 0, 0);
    if (bmp.close) bmp.close();
    return cx.getImageData(0, 0, oc.width, oc.height);
  } catch (e) { return null; }
}

async function decodeJpegSafe(bytes) {
  // Browser decoders are much faster than the WASM decoder. Use them for both the
  // reference and the check image, so the SSIM comparison stays consistent.
  const comps = jpegComponents(bytes);
  if (comps === 4) return nativeDecodeJpeg(bytes);
  const nat = await nativeDecodeJpeg(bytes);
  if (nat) return nat;
  return decodeJpegBytes(bytes);
}

async function readSmask(ctx, dict) {
  const sm = dict.get(N('SMask'));
  if (!(sm instanceof PDFRef)) return null;
  let st;
  try { st = ctx.lookup(sm); } catch (e) { return null; }
  if (!(st instanceof PDFRawStream)) return null;
  const dec = await decodeImageStream(ctx, st, 0);
  if (!dec || dec.width * dec.height === 0) return null;
  const gray = new Uint8Array(dec.width * dec.height);
  const rd = dec.rgba;
  for (let i = 0, j = 0; i < gray.length; i++, j += 4) gray[i] = rd[j];
  return { gray, w: dec.width, h: dec.height };
}

async function decodeImageStream(ctx, stream, depth) {
  if (depth > 2) return null;
  const dict = stream.dict;
  const im = res(ctx, dict.lookup(N('ImageMask')));
  if (im instanceof PDFBool && im.asBoolean()) return null;
  const w = Math.round(numOf(ctx, dict, 'Width', 0));
  const h = Math.round(numOf(ctx, dict, 'Height', 0));
  if (!(w > 0 && h > 0)) return null;
  const cs = parseColorSpace(ctx, dict.lookup(N('ColorSpace')));
  if (!cs) return null;
  const filters = filtersOf(ctx, dict);
  const last = filters.length ? filters[filters.length - 1] : null;
  if (last && (last.name === '/DCTDecode' || last.name === '/DCT')) {
    let data = stream.contents;
    for (let i = 0; i < filters.length - 1; i++) {
      data = applyFilterStep(ctx, data, filters[i], { colors: 1, bpc: 8, columns: w });
      if (!data) return null;
    }
    const comps = jpegComponents(data);
    const img = await decodeJpegSafe(data);
    if (!img) return null;
    const gray = cs.type === 'gray' && comps === 1;
    const alpha = depth < 2 ? await readSmask(ctx, dict) : null;
    return { rgba: img.data, width: img.width, height: img.height, gray, alpha };
  }
  if (last && (last.name === '/JPXDecode' || last.name === '/JBIG2Decode' || last.name === '/CCITTFaxDecode' || last.name === '/LZWDecode' || last.name === '/LZW')) return null;
  const bpc = numOf(ctx, dict, 'BitsPerComponent', 8);
  if (bpc !== 8) return null;
  let raw = stream.contents;
  for (const f of filters) {
    raw = applyFilterStep(ctx, raw, f, { colors: cs.samples, bpc: 8, columns: w });
    if (!raw) return null;
  }
  const rgba = expandToRGBA(ctx, raw, w, h, cs, dict);
  if (!rgba) return null;
  const alpha = depth < 2 ? await readSmask(ctx, dict) : null;
  return { rgba, width: w, height: h, gray: cs.type === 'gray', alpha };
}

// ---------------------------------------------------------------------------
// Resampling, SSIM
// ---------------------------------------------------------------------------

function lanczosKernel(x) {
  if (x === 0) return 1;
  if (x <= -3 || x >= 3) return 0;
  const px = Math.PI * x;
  return (Math.sin(px) / px) * (Math.sin(px / 3) / (px / 3));
}

function lanczosWeights(srcLen, dstLen) {
  const ratio = srcLen / dstLen;
  const scale = Math.max(1, ratio);
  const support = 3 * scale;
  const table = new Array(dstLen);
  for (let i = 0; i < dstLen; i++) {
    const center = (i + 0.5) * ratio - 0.5;
    const left = Math.max(0, Math.floor(center - support));
    const right = Math.min(srcLen - 1, Math.ceil(center + support));
    const n = right - left + 1;
    const ws = new Float32Array(n);
    let sum = 0;
    for (let k = 0; k < n; k++) { const wt = lanczosKernel((left + k - center) / scale); ws[k] = wt; sum += wt; }
    if (sum !== 0) { for (let k = 0; k < n; k++) ws[k] /= sum; }
    else ws[Math.min(n - 1, Math.round(center - left))] = 1;
    table[i] = { left, ws };
  }
  return table;
}

function lanczosResize(src, w, h, nw, nh) {
  let tmp;
  if (nw !== w) {
    tmp = new Float32Array(h * nw * 4);
    const WX = lanczosWeights(w, nw);
    for (let y = 0; y < h; y++) {
      const rowIn = y * w * 4;
      const rowOut = y * nw * 4;
      for (let x = 0; x < nw; x++) {
        const ent = WX[x];
        const left = ent.left;
        const ws = ent.ws;
        const cnt = ws.length;
        let r = 0, g = 0, b = 0, a = 0;
        for (let k = 0; k < cnt; k++) {
          const off = rowIn + (left + k) * 4;
          const wt = ws[k];
          r += src[off] * wt; g += src[off + 1] * wt; b += src[off + 2] * wt; a += src[off + 3] * wt;
        }
        const o = rowOut + x * 4;
        tmp[o] = r; tmp[o + 1] = g; tmp[o + 2] = b; tmp[o + 3] = a;
      }
    }
  } else {
    tmp = new Float32Array(w * h * 4);
    for (let i = 0; i < src.length; i++) tmp[i] = src[i];
  }
  const out = new Uint8ClampedArray(nw * nh * 4);
  if (nh !== h) {
    const WY = lanczosWeights(h, nh);
    for (let y = 0; y < nh; y++) {
      const ent = WY[y];
      const left = ent.left;
      const ws = ent.ws;
      const cnt = ws.length;
      const rowOut = y * nw * 4;
      for (let x = 0; x < nw; x++) {
        let r = 0, g = 0, b = 0, a = 0;
        for (let k = 0; k < cnt; k++) {
          const off = ((left + k) * nw + x) * 4;
          const wt = ws[k];
          r += tmp[off] * wt; g += tmp[off + 1] * wt; b += tmp[off + 2] * wt; a += tmp[off + 3] * wt;
        }
        const o = rowOut + x * 4;
        out[o] = r; out[o + 1] = g; out[o + 2] = b; out[o + 3] = a;
      }
    }
  } else {
    for (let i = 0; i < tmp.length; i++) out[i] = tmp[i];
  }
  return out;
}

export async function resizeImage(rgba, w, h, nw, nh) {
  if (nw === w && nh === h) return rgba;
  if (typeof OffscreenCanvas !== 'undefined' && typeof createImageBitmap === 'function' && typeof ImageData !== 'undefined') {
    try {
      const src = rgba instanceof Uint8ClampedArray ? rgba : new Uint8ClampedArray(rgba.buffer, rgba.byteOffset, rgba.byteLength);
      const bmp = await createImageBitmap(new ImageData(src, w, h));
      const oc = new OffscreenCanvas(nw, nh);
      const cx = oc.getContext('2d', { willReadFrequently: true });
      cx.imageSmoothingEnabled = true;
      cx.imageSmoothingQuality = 'high';
      cx.drawImage(bmp, 0, 0, nw, nh);
      if (bmp.close) bmp.close();
      return cx.getImageData(0, 0, nw, nh).data;
    } catch (e) { /* fall back to JS Lanczos */ }
  }
  return lanczosResize(rgba, w, h, nw, nh);
}

function grayArray(rgba, n) {
  const g = new Float32Array(n);
  for (let i = 0, j = 0; i < n; i++, j += 4) g[i] = 0.299 * rgba[j] + 0.587 * rgba[j + 1] + 0.114 * rgba[j + 2];
  return g;
}

export function ssimGrayOf(a, b, w, h) {
  const n = w * h;
  const C1 = (0.01 * 255) * (0.01 * 255);
  const C2 = (0.03 * 255) * (0.03 * 255);
  const B = 8;
  const bw = Math.floor(w / B);
  const bh = Math.floor(h / B);
  if (bw < 1 || bh < 1) {
    let ma = 0, mb = 0;
    for (let i = 0; i < n; i++) { ma += a[i]; mb += b[i]; }
    ma /= n; mb /= n;
    let va = 0, vb = 0, cov = 0;
    for (let i = 0; i < n; i++) { const da = a[i] - ma, db = b[i] - mb; va += da * da; vb += db * db; cov += da * db; }
    va /= n; vb /= n; cov /= n;
    return Math.max(-1, Math.min(1, ((2 * ma * mb + C1) * (2 * cov + C2)) / ((ma * ma + mb * mb + C1) * (va + vb + C2))));
  }
  let sum = 0;
  let cnt = 0;
  const inv = 1 / 64;
  for (let by = 0; by < bh; by++) {
    const yBase = by * B;
    for (let bx = 0; bx < bw; bx++) {
      const xBase = bx * B;
      let sa = 0, sb = 0, saa = 0, sbb = 0, sab = 0;
      for (let y = 0; y < B; y++) {
        const off = (yBase + y) * w + xBase;
        for (let x = 0; x < B; x++) {
          const va = a[off + x], vb = b[off + x];
          sa += va; sb += vb; saa += va * va; sbb += vb * vb; sab += va * vb;
        }
      }
      const ma = sa * inv, mb = sb * inv;
      const vxa = saa * inv - ma * ma, vxb = sbb * inv - mb * mb, cv = sab * inv - ma * mb;
      sum += ((2 * ma * mb + C1) * (2 * cv + C2)) / ((ma * ma + mb * mb + C1) * (vxa + vxb + C2));
      cnt++;
    }
  }
  return Math.max(-1, Math.min(1, sum / cnt));
}

function targetDims(w, h, dwIn, dhIn, params) {
  const kind = params.resize || 'none';
  if (kind === 'none') return [w, h];
  if (kind === 'scale') {
    let s = Number(params.scale) || 1;
    const floor = Number(params.dpi_floor) || 0;
    if (floor > 0) s = Math.max(s, (floor * dwIn) / w, (floor * dhIn) / h);
    s = Math.min(1, s);
    if (s >= 0.999) return [w, h];
    return [Math.max(1, Math.round(w * s)), Math.max(1, Math.round(h * s))];
  }
  if (kind === 'cap') {
    const cap = Number(params.dpi_cap) || 0;
    if (cap <= 0) return [w, h];
    const nw = Math.min(w, Math.max(1, Math.round(dwIn * cap)));
    if (nw >= w) return [w, h];
    const nh = Math.min(h, Math.max(1, Math.round((h * nw) / w)));
    return [nw, nh];
  }
  return [w, h];
}

// ---------------------------------------------------------------------------
// Scan / analyse
// ---------------------------------------------------------------------------

export async function loadPdf(bytes) {
  try {
    return await PDFDocument.load(bytes, { updateMetadata: false, throwOnInvalidObject: false });
  } catch (e) {
    const msg = String((e && e.name) || '') + ' ' + String((e && e.message) || '');
    if (/Encrypt/i.test(msg)) { const err = new Error('password'); err.code = 'password'; throw err; }
    const err = new Error('badpdf'); err.code = 'badpdf'; throw err;
  }
}

export async function analyzePdf(bytes, onProgress) {
  let doc;
  try {
    doc = await loadPdf(bytes);
  } catch (e) {
    if (e && e.code) throw e;
    const err = new Error('badpdf'); err.code = 'badpdf'; throw err;
  }
  return analyzeDoc(doc, onProgress, bytes.length || 0);
}

export async function analyzeDoc(doc, onProgress, sourceSize) {
  const ctx = doc.context;
  const count = doc.getPageCount();
  const pageInfo = [];
  let totalImages = 0;
  let totalImageBytes = 0;
  let maxDpi = 0;
  let coloredPages = 0;
  const srcPages = doc.getPages();
  for (let i = 0; i < count; i++) {
    const page = srcPages[i];
    const placements = pagePlacements(doc, page);
    const imgs = [];
    for (const ent of placements.values()) {
      let stream;
      try { stream = ctx.lookup(ent.ref); } catch (e) { continue; }
      if (!(stream instanceof PDFRawStream)) continue;
      if (dictStr(ctx, stream.dict, 'Subtype') !== '/Image') continue;
      const w = Math.round(numOf(ctx, stream.dict, 'Width', 0));
      const h = Math.round(numOf(ctx, stream.dict, 'Height', 0));
      if (w < TINY_SIDE || h < TINY_SIDE || w * h < TINY_AREA) continue;
      const dwIn = Math.max(1e-3, (ent.x1 - ent.x0) / 72);
      const dhIn = Math.max(1e-3, (ent.y1 - ent.y0) / 72);
      const dpi = Math.min(w / dwIn, h / dhIn);
      const csName = (() => {
        try {
          const v = res(ctx, stream.dict.lookup(N('ColorSpace')));
          if (v instanceof PDFName) return v.asString();
          if (v instanceof PDFArray) { const f = res(ctx, v.get(0)); return f instanceof PDFName ? f.asString() : ''; }
          return '';
        } catch (e) { return ''; }
      })();
      imgs.push({
        w, h,
        dpi: Math.round(Math.min(dpi, 2400) * 10) / 10,
        bytes: stream.contents.length,
        color: !(csName === '/DeviceGray' || csName === '/CalGray' || csName === '/G'),
      });
    }
    const ib = imgs.reduce((a, x) => a + x.bytes, 0);
    const colorImgs = imgs.filter((x) => x.color).length;
    const size = page.getSize();
    pageInfo.push({
      i,
      w: Math.round(size.width * 10) / 10,
      h: Math.round(size.height * 10) / 10,
      img_count: imgs.length,
      img_bytes: ib,
      color_imgs: colorImgs,
      max_dpi: imgs.reduce((a, x) => Math.max(a, x.dpi), 0),
    });
    totalImages += imgs.length;
    totalImageBytes += ib;
    maxDpi = Math.max(maxDpi, ...imgs.map((x) => x.dpi), 0);
    if (colorImgs > 0) coloredPages++;
    if (onProgress && (i % 8 === 7 || i === count - 1)) {
      onProgress(i + 1, count);
      await yieldToLoop();
    }
  }
  return {
    pages: count,
    page_info: pageInfo,
    total_images: totalImages,
    total_image_bytes: totalImageBytes,
    max_dpi: Math.round(maxDpi * 10) / 10,
    colored_image_pages: coloredPages,
    source_size: sourceSize || 0,
  };
}

// ---------------------------------------------------------------------------
// Image rewriting
// ---------------------------------------------------------------------------

async function rewriteSmask(ctx, smaskRef, alpha, nw, nh) {
  let gray = alpha.gray;
  let w = alpha.w;
  let h = alpha.h;
  if (w !== nw || h !== nh) {
    const rgba = new Uint8ClampedArray(nw * nh * 4);
    for (let y = 0; y < nh; y++) {
      const sy = Math.min(h - 1, Math.floor((y * h) / nh));
      for (let x = 0; x < nw; x++) {
        const sx = Math.min(w - 1, Math.floor((x * w) / nw));
        const v = gray[sy * w + sx];
        const o = (y * nw + x) * 4;
        rgba[o] = v; rgba[o + 1] = v; rgba[o + 2] = v; rgba[o + 3] = 255;
      }
    }
    const resized = await resizeImage(rgba, nw, nh, nw, nh);
    gray = new Uint8Array(nw * nh);
    for (let i = 0, j = 0; i < gray.length; i++, j += 4) gray[i] = resized[j];
  }
  const z = zlibSync(gray, { level: 9 });
  const nd = PDFDict.withContext(ctx);
  nd.set(N('Type'), N('XObject'));
  nd.set(N('Subtype'), N('Image'));
  nd.set(N('Width'), PDFNumber.of(nw));
  nd.set(N('Height'), PDFNumber.of(nh));
  nd.set(N('ColorSpace'), N('DeviceGray'));
  nd.set(N('BitsPerComponent'), PDFNumber.of(8));
  nd.set(N('Filter'), N('FlateDecode'));
  ctx.assign(smaskRef, PDFRawStream.of(nd, z));
}

async function rewriteOneImage(ctx, ent, params, tm) {
  const T0 = performance.now();
  const ref = ent.ref;
  let stream;
  try { stream = ctx.lookup(ref); } catch (e) { return { status: 'skipped', before: 0 }; }
  if (!(stream instanceof PDFRawStream)) return { status: 'skipped', before: 0 };
  const before = stream.contents.length;
  if (dictStr(ctx, stream.dict, 'Subtype') !== '/Image') return { status: 'skipped', before };
  const w = Math.round(numOf(ctx, stream.dict, 'Width', 0));
  const h = Math.round(numOf(ctx, stream.dict, 'Height', 0));
  if (w < TINY_SIDE || h < TINY_SIDE || w * h < TINY_AREA) return { status: 'skipped', before };
  const bbW = ent.x1 - ent.x0;
  const bbH = ent.y1 - ent.y0;
  const dwIn = bbW / 72;
  const dhIn = bbH / 72;
  if (dwIn <= 0.02 || dhIn <= 0.02) return { status: 'skipped', before };
  let dec;
  try { dec = await decodeImageStream(ctx, stream, 0); } catch (e) { dec = null; }
  const T1 = performance.now();
  if (tm) tm.decode = (tm.decode || 0) + (T1 - T0);
  if (!dec || !dec.rgba || !dec.width || !dec.height) return { status: 'skipped', before };
  const w0 = dec.width;
  const h0 = dec.height;
  const dims = targetDims(w0, h0, dwIn, dhIn, params);
  const nw = dims[0];
  const nh = dims[1];
  const resized = nw !== w0 || nh !== h0;
  let rgba = dec.rgba;
  if (resized) {
    try { rgba = await resizeImage(dec.rgba, w0, h0, nw, nh); } catch (e) { return { status: 'skipped', before }; }
  }
  const T2 = performance.now();
  if (tm) tm.resize = (tm.resize || 0) + (T2 - T1);
  const gray = !!dec.gray;
  const sub = params.sub || 0;
  const q0 = Math.max(1, Math.min(100, Math.round(params.q || 80)));
  let chosenQ = q0;
  let data;
  try { data = await encodeRgba(rgba, nw, nh, { q: chosenQ, sub, gray }); } catch (e) { return { status: 'skipped', before }; }
  const T3 = performance.now();
  if (tm) tm.encode = (tm.encode || 0) + (T3 - T2);
  if (data.length >= before && !resized) {
    const T3b = performance.now();
    if (tm) tm.ssim = (tm.ssim || 0) + (T3b - T3);
    return { status: 'skipped', before };
  }
  let ssimVal = null;
  try {
    const gRef = grayArray(rgba, nw * nh);
    const check = async (buf) => {
      const b = await decodeJpegSafe(buf);
      if (!b || b.width !== nw || b.height !== nh) return null;
      return ssimGrayOf(gRef, grayArray(b.data, nw * nh), nw, nh);
    };
    ssimVal = await check(data);
    if (ssimVal !== null && ssimVal < SSIM_FLOOR) {
      for (const q2 of [Math.min(96, q0 + 6), 96]) {
        if (q2 <= chosenQ) continue;
        let d2;
        try { d2 = await encodeRgba(rgba, nw, nh, { q: q2, sub, gray }); } catch (e) { continue; }
        const s2 = await check(d2);
        if (s2 !== null && s2 > ssimVal) { chosenQ = q2; data = d2; ssimVal = s2; }
        if (ssimVal !== null && ssimVal >= SSIM_FLOOR) break;
      }
    }
  } catch (e) { ssimVal = null; }
  const T4 = performance.now();
  if (tm) tm.ssim = (tm.ssim || 0) + (T4 - T3);
  if (ssimVal !== null && ssimVal < SSIM_FLOOR) return { status: 'skipped', before };
  if (data.length >= before && !resized) return { status: 'skipped', before };

  const smaskRaw = stream.dict.get(N('SMask'));
  const nd = PDFDict.withContext(ctx);
  nd.set(N('Type'), N('XObject'));
  nd.set(N('Subtype'), N('Image'));
  nd.set(N('Width'), PDFNumber.of(nw));
  nd.set(N('Height'), PDFNumber.of(nh));
  nd.set(N('BitsPerComponent'), PDFNumber.of(8));
  nd.set(N('ColorSpace'), N(gray ? 'DeviceGray' : 'DeviceRGB'));
  nd.set(N('Filter'), N('DCTDecode'));
  if (smaskRaw instanceof PDFRef) nd.set(N('SMask'), smaskRaw);
  try {
    ctx.assign(ref, PDFRawStream.of(nd, data));
  } catch (e) { return { status: 'skipped', before }; }
  if (smaskRaw instanceof PDFRef && dec.alpha) {
    try { await rewriteSmask(ctx, smaskRaw, dec.alpha, nw, nh); } catch (e) { /* keep the original mask */ }
  }
  return {
    status: 'changed', before, after: data.length,
    log: {
      xref: ref.objectNumber, from: [w0, h0], to: [nw, nh], q: chosenQ,
      ssim: ssimVal !== null ? Math.round(ssimVal * 10000) / 10000 : null,
      before, after: data.length,
    },
  };
}

async function rewriteDocumentImages(doc, params, hooks) {
  const ctx = doc.context;
  const pages = doc.getPages();
  const stats = { before: 0, after: 0, changed: 0, skipped: 0 };
  const log = [];
  const seen = new Set();
  for (let pi = 0; pi < pages.length; pi++) {
    if (hooks.isCanceled && hooks.isCanceled()) throw canceledError();
    const placements = pagePlacements(doc, pages[pi]);
    for (const [key, ent] of placements) {
      if (seen.has(key)) continue;
      seen.add(key);
      if (hooks.isCanceled && hooks.isCanceled()) throw canceledError();
      let r;
      try { r = await rewriteOneImage(ctx, ent, params, hooks.tm || null); } catch (e) { r = { status: 'skipped', before: 0 }; }
      stats.before += r.before || 0;
      if (r.status === 'changed') { stats.changed++; stats.after += r.after || 0; if (r.log) log.push(r.log); }
      else stats.skipped++;
    }
    if (hooks.onPageDone) hooks.onPageDone(pi);
  }
  return { stats, log };
}

function copyMeta(src, out) {
  try {
    const t = src.getTitle();
    if (t) out.setTitle(String(t));
    const a = src.getAuthor();
    if (a) out.setAuthor(String(a));
    const s = src.getSubject();
    if (s) out.setSubject(String(s));
    const k = src.getKeywords();
    if (k) out.setKeywords(String(k).split(/\s+/).filter(Boolean));
  } catch (e) { /* metadata is optional */ }
}

function compressPlainStreams(doc) {
  const ctx = doc.context;
  const jobs = [];
  for (const [ref, obj] of ctx.enumerateIndirectObjects()) {
    if (!(obj instanceof PDFRawStream)) continue;
    const d = obj.dict;
    try {
      if (d.get(N('Filter')) || d.get(N('DecodeParms'))) continue;
      const sub = d.lookup(N('Subtype'));
      if (sub instanceof PDFName && sub.asString() === '/Image') continue;
      if (!obj.contents || obj.contents.length < 32) continue;
      const z = zlibSync(obj.contents, { level: 9 });
      if (z.length >= obj.contents.length) continue;
      const nd = PDFDict.withContext(ctx);
      for (const k of d.keys()) {
        const ks = k.asString();
        if (ks === '/Filter' || ks === '/Length' || ks === '/DecodeParms') continue;
        nd.set(k, d.get(k));
      }
      nd.set(N('Filter'), N('FlateDecode'));
      jobs.push([ref, PDFRawStream.of(nd, z)]);
    } catch (e) { /* leave this stream as is */ }
  }
  for (const [ref, st] of jobs) {
    try { ctx.assign(ref, st); } catch (e) { /* ignore */ }
  }
}

// Builds one unit (page range) PDF from a loaded source document.
// opts: { pages, mode: 'images'|'structural', params, edits, cropBoxes, isCanceled, onPageDone(unitPageIndex) }
export async function buildUnit(sourceDoc, opts) {
  const pages = opts.pages;
  const out = await PDFDocument.create();
  let copied;
  try {
    copied = await out.copyPages(sourceDoc, pages);
  } catch (e) {
    throw new Error('copy: ' + ((e && e.message) || e));
  }
  const rotMap = (opts.edits && opts.edits.rotate) || {};
  const cropBoxes = opts.cropBoxes || null;
  const stats = { before: 0, after: 0, changed: 0, skipped: 0 };
  const log = [];
  for (let k = 0; k < copied.length; k++) {
    const pno = pages[k];
    const pg = copied[k];
    const rot = Number(rotMap[String(pno)] || rotMap[pno] || 0);
    if (rot) {
      try {
        const cur = pg.getRotation().angle || 0;
        pg.setRotation(degrees((((cur + rot) % 360) + 360) % 360));
      } catch (e) { /* ignore */ }
    }
    const cb = cropBoxes && cropBoxes[String(pno)];
    if (cb && cb.length === 4) {
      const w = cb[2] - cb[0];
      const h = cb[3] - cb[1];
      if (w > 4 && h > 4) {
        try { pg.setCropBox(cb[0], cb[1], w, h); } catch (e) { /* ignore */ }
      }
    }
    out.addPage(pg);
  }
  copyMeta(sourceDoc, out);
  if (opts.mode === 'images') {
    const r = await rewriteDocumentImages(out, opts.params || {}, {
      isCanceled: opts.isCanceled,
      onPageDone: opts.onPageDone,
      tm: opts.tm || null,
    });
    stats.before = r.stats.before; stats.after = r.stats.after; stats.changed = r.stats.changed; stats.skipped = r.stats.skipped;
    log.push(...r.log);
  } else if (opts.mode === 'structural') {
    compressPlainStreams(out);
    if (opts.onPageDone) { for (let k = 0; k < pages.length; k++) opts.onPageDone(k); }
  }
  const bytes = await out.save({ useObjectStreams: true, updateFieldAppearances: false });
  return { bytes, stats, log, timing: opts.tm || null };
}

// Merge unit PDFs into one document.
export async function mergeUnits(unitBytesList, onProgress, isCanceled) {
  const out = await PDFDocument.create();
  let total = 0;
  const n = unitBytesList.length;
  for (let i = 0; i < n; i++) {
    if (isCanceled && isCanceled()) throw canceledError();
    const ud = await PDFDocument.load(unitBytesList[i], { updateMetadata: false });
    const idxs = ud.getPageIndices();
    const copied = await out.copyPages(ud, idxs);
    for (const p of copied) out.addPage(p);
    total += idxs.length;
    if (onProgress) onProgress(i + 1, n);
    await yieldToLoop();
  }
  const bytes = await out.save({ useObjectStreams: true, updateFieldAppearances: false });
  return { bytes, pages: total };
}

// Assemble raster pages (already-rendered JPEGs) into a PDF, one image per page.
export async function assembleRasterPages(pages) {
  const out = await PDFDocument.create();
  for (const p of pages) {
    const img = await out.embedJpg(p.jpeg);
    const pg = out.addPage([p.ptsW, p.ptsH]);
    pg.drawImage(img, { x: 0, y: 0, width: p.ptsW, height: p.ptsH });
  }
  const bytes = await out.save({ useObjectStreams: true, updateFieldAppearances: false });
  return { bytes };
}

