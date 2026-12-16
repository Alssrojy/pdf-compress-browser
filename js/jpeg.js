// JPEG codec layer (MozJPEG compiled to WebAssembly) with strict encoder control:
// 4:4:4 (chroma_subsample 1) or 4:2:0 (chroma_subsample 2), quality, grayscale, baseline stream.
import { init as encInit, default as enc } from '../vendor/jsquash/encode.js';
import { init as decInit, default as dec } from '../vendor/jsquash/decode.js';

let ready = null;

export function initJpeg(encBuf, decBuf) {
  if (!ready) {
    ready = (async () => {
      await encInit({ wasmBinary: encBuf });
      await decInit({ wasmBinary: decBuf });
    })();
  }
  return ready;
}

function clamped(rgba, w, h) {
  if (rgba instanceof Uint8ClampedArray) return rgba;
  return new Uint8ClampedArray(rgba.buffer, rgba.byteOffset, rgba.byteLength);
}

// opts: { q, sub (0 => 4:4:4, 2 => 4:2:0), gray }
export async function encodeRgba(rgba, w, h, opts) {
  await ready;
  const gray = !!opts.gray;
  const sub = opts.sub === 2 ? 2 : 0;
  const options = {
    quality: Math.max(1, Math.min(100, Math.round(opts.q))),
    auto_subsample: false,
    chroma_subsample: (gray || sub === 0) ? 1 : 2,
    color_space: gray ? 1 : 3,
    progressive: false,
    baseline: false,
    optimize_coding: true,
  };
  const data = clamped(rgba, w, h);
  const buf = await enc({ data, width: w, height: h }, options);
  return new Uint8Array(buf);
}

export async function decodeJpegBytes(bytes) {
  await ready;
  const b = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  const ab = b.buffer.slice(b.byteOffset, b.byteOffset + b.byteLength);
  return dec(ab, {});
}

// Number of components in the JPEG frame header (1 = gray, 3 = YCbCr/RGB, 4 = CMYK/YCCK).
export function jpegComponents(bytes) {
  let i = 2;
  const n = bytes.length;
  while (i + 9 < n) {
    if (bytes[i] !== 0xFF) { i++; continue; }
    const m = bytes[i + 1];
    if (m === 0xFF) { i++; continue; }
    if (m === 0xD8 || m === 0x01 || (m >= 0xD0 && m <= 0xD7)) { i += 2; continue; }
    if (m === 0xD9 || m === 0xDA) break;
    const len = (bytes[i + 2] << 8) | bytes[i + 3];
    if (m >= 0xC0 && m <= 0xCF && m !== 0xC4 && m !== 0xC8 && m !== 0xCC) return bytes[i + 9];
    i += 2 + len;
  }
  return 0;
}
