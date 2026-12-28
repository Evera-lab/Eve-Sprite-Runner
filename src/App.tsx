import React, { useState, useEffect, useRef, useCallback, useMemo } from "react";

/* ============================================================
   PIXEL STUDIO - Sprite Editor & Animation Maker
   Fully client-side. Local file processing. IndexedDB storage.
   ============================================================ */

// ---------------- Utilities ----------------

const uid = () => (crypto && crypto.randomUUID) ? crypto.randomUUID() : "id-" + Math.random().toString(36).slice(2) + Date.now().toString(36);
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));

function saveBlob(blob, filename) {
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url; a.download = filename;
  document.body.appendChild(a);
  a.click();
  setTimeout(() => { URL.revokeObjectURL(url); a.remove(); }, 2000);
}

function formatBytes(n) {
  if (!n && n !== 0) return "?";
  if (n < 1024) return n + " B";
  if (n < 1024 * 1024) return (n / 1024).toFixed(1) + " KB";
  return (n / (1024 * 1024)).toFixed(2) + " MB";
}

const sanitizeName = (s) => (s || "anim").replace(/[^a-zA-Z0-9_-]+/g, "_").replace(/^_+|_+$/g, "") || "anim";

function blobToDataURL(blob) {
  return new Promise((res, rej) => {
    const r = new FileReader();
    r.onload = () => res(r.result);
    r.onerror = rej;
    r.readAsDataURL(blob);
  });
}

function canvasToBlob(canvas, type) {
  return new Promise((res, rej) => canvas.toBlob(b => b ? res(b) : rej(new Error("toBlob failed")), type || "image/png"));
}

// ---------------- Name utilities ----------------

const stripExt = (n) => n.replace(/\.[^.]+$/, "");
function groupOf(name) {
  let base = stripExt(name).toLowerCase();
  base = base.replace(/[\s_\-.\(\)\[\]]*\d+[\s_\-.\(\)\[\]]*$/, ""); // trailing numbers + separators
  base = base.replace(/[\s_\-.\(\)\[\]]+$/, "");
  return base || stripExt(name).toLowerCase();
}
const SORTS = [
  { id: "upload", label: "Upload order" },
  { id: "alpha", label: "Alphabetical" },
  { id: "numeric", label: "Numerical (natural)" },
];
function makeCmp(mode) {
  const nat = new Intl.Collator(undefined, { numeric: true, sensitivity: "base" });
  const plain = new Intl.Collator(undefined, { sensitivity: "base" });
  if (mode === "numeric") return (a, b) => nat.compare(a.name, b.name) || (a.order - b.order);
  if (mode === "alpha") return (a, b) => plain.compare(a.name, b.name) || (a.order - b.order);
  return (a, b) => (a.order - b.order);
}

// ---------------- Binary helpers (CRC, ZIP, PNG, APNG, GIF) ----------------

const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
    t[n] = c;
  }
  return t;
})();
function crc32(buf) {
  let c = 0xFFFFFFFF;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xFF] ^ (c >>> 8);
  return (c ^ 0xFFFFFFFF) >>> 0;
}

async function deflateZlib(u8) {
  if (typeof CompressionStream === "undefined") throw new Error("CompressionStream not supported in this browser");
  const cs = new CompressionStream("deflate");
  const st = new Blob([u8]).stream().pipeThrough(cs);
  return new Uint8Array(await new Response(st).arrayBuffer());
}
async function inflateRaw(u8) {
  if (typeof DecompressionStream === "undefined") throw new Error("DecompressionStream not supported in this browser");
  const ds = new DecompressionStream("deflate-raw");
  const st = new Blob([u8]).stream().pipeThrough(ds);
  return new Uint8Array(await new Response(st).arrayBuffer());
}

function pngChunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out.subarray(4, 8 + data.length)));
  return out;
}

// Pack RGBA into PNG scanlines (filter 0 per row)
function packScanlines(rgba, w, h) {
  const stride = w * 4;
  const raw = new Uint8Array((stride + 1) * h);
  for (let y = 0; y < h; y++) {
    raw[y * (stride + 1)] = 0;
    raw.set(rgba.subarray(y * stride, (y + 1) * stride), y * (stride + 1) + 1);
  }
  return raw;
}

function makeIHDR(w, h) {
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, w); dv.setUint32(4, h);
  ihdr[8] = 8; ihdr[9] = 6; // 8-bit RGBA
  return ihdr;
}

const PNG_SIG = new Uint8Array([0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A]);

async function encodePNG(rgba, w, h) {
  const idat = await deflateZlib(packScanlines(rgba, w, h));
  return new Blob([PNG_SIG, pngChunk("IHDR", makeIHDR(w, h)), pngChunk("IDAT", idat), pngChunk("IEND", new Uint8Array(0))], { type: "image/png" });
}

// frames: [{rgba, w, h, delayMs}], all same size
async function encodeAPNG(frames, loop) {
  const w = frames[0].w, h = frames[0].h;
  const parts = [PNG_SIG];
  const actl = new Uint8Array(8);
  const adv = new DataView(actl.buffer);
  adv.setUint32(0, frames.length);
  adv.setUint32(4, loop ? 0 : 1);
  parts.push(pngChunk("acTL", actl));
  let seq = 0;
  for (let i = 0; i < frames.length; i++) {
    const f = frames[i];
    const fctl = new Uint8Array(26);
    const dv = new DataView(fctl.buffer);
    dv.setUint32(0, w); dv.setUint32(4, h);
    dv.setUint32(8, 0); dv.setUint32(12, 0); // x,y offset
    dv.setUint16(16, f.delayMs); dv.setUint16(18, 1000); // delay num/den
    fctl[20] = 0; // dispose: none (frames are full-size replacements)
    fctl[21] = 0; // blend: source
    dv.setUint32(22, seq++);
    parts.push(pngChunk("fcTL", fctl));
    const packed = packScanlines(f.rgba, f.w, f.h);
    const deflated = await deflateZlib(packed);
    if (i === 0) {
      parts.push(pngChunk("IDAT", deflated));
    } else {
      const fdat = new Uint8Array(4 + deflated.length);
      new DataView(fdat.buffer).setUint32(0, seq++);
      fdat.set(deflated, 4);
      parts.push(pngChunk("fdAT", fdat));
    }
  }
  parts.push(pngChunk("IEND", new Uint8Array(0)));
  return new Blob(parts, { type: "image/png" });
}

// GIF LZW encoder (minCodeSize = 8)
function lzwEncode(indices, minCodeSize) {
  const clearCode = 1 << minCodeSize, eoiCode = clearCode + 1;
  let codeSize = minCodeSize + 1;
  let next = eoiCode + 1;
  const dict = new Map();
  const bytes = [];
  let bitBuf = 0, bitCnt = 0;
  const write = (code) => {
    bitBuf |= code << bitCnt;
    bitCnt += codeSize;
    while (bitCnt >= 8) { bytes.push(bitBuf & 0xff); bitBuf >>>= 8; bitCnt -= 8; }
  };
  const codeOf = (w) => w.indexOf(",") === -1 ? parseInt(w, 10) : dict.get(w);
  write(clearCode);
  let w = String(indices[0]);
  for (let i = 1; i < indices.length; i++) {
    const c = indices[i];
    const wc = w + "," + c;
    if (dict.has(wc)) { w = wc; continue; }
    write(codeOf(w));
    if (next < 4096) {
      dict.set(wc, next++);
      if (next > (1 << codeSize) && codeSize < 12) codeSize++;
    } else {
      write(clearCode);
      dict.clear(); next = eoiCode + 1; codeSize = minCodeSize + 1;
    }
    w = String(c);
  }
  write(codeOf(w));
  write(eoiCode);
  if (bitCnt > 0) bytes.push(bitBuf & 0xff);
  return bytes;
}

// frames: [{rgba,w,h,delayMs}], all same size
async function encodeGIF(frames, loop) {
  const w = frames[0].w, h = frames[0].h;
  const enc = new TextEncoder();
  const parts = [];
  parts.push(enc.encode("GIF89a"));
  const lsd = new Uint8Array(7);
  const ldv = new DataView(lsd.buffer);
  ldv.setUint16(0, w, true); ldv.setUint16(2, h, true);
  lsd[4] = 0xF7; // GCT present, 256 entries
  parts.push(lsd);
  const pal = new Uint8Array(768);
  let pi = 0;
  for (let r = 0; r < 6; r++) for (let g = 0; g < 6; g++) for (let b = 0; b < 6; b++) {
    pal[pi++] = r * 51; pal[pi++] = g * 51; pal[pi++] = b * 51;
  }
  for (let i = 0; i < 39; i++) { const v = clamp(Math.round(10 + i * 6.05), 0, 255); pal[pi++] = v; pal[pi++] = v; pal[pi++] = v; }
  parts.push(pal); // index 255 = black, used as transparent
  if (loop) {
    parts.push(new Uint8Array([0x21, 0xFF, 0x0B]));
    parts.push(enc.encode("NETSCAPE2.0"));
    parts.push(new Uint8Array([0x03, 0x01, 0x00, 0x00, 0x00]));
  }
  for (const f of frames) {
    const delay = clamp(Math.round(f.delayMs / 10), 2, 65535);
    parts.push(new Uint8Array([0x21, 0xF9, 0x04, 0x09, delay & 255, (delay >> 8) & 255, 255, 0x00]));
    const id = new Uint8Array(10);
    const dv = new DataView(id.buffer);
    id[0] = 0x2C;
    dv.setUint16(1, 0, true); dv.setUint16(3, 0, true);
    dv.setUint16(5, w, true); dv.setUint16(7, h, true);
    parts.push(id);
    const n = w * h;
    const idx = new Uint8Array(n);
    const px = f.rgba;
    for (let i = 0; i < n; i++) {
      if (px[i * 4 + 3] < 128) { idx[i] = 255; continue; }
      const r = clamp(Math.round(px[i * 4] / 51), 0, 5);
      const g = clamp(Math.round(px[i * 4 + 1] / 51), 0, 5);
      const b = clamp(Math.round(px[i * 4 + 2] / 51), 0, 5);
      idx[i] = r * 36 + g * 6 + b;
    }
    const lzw = lzwEncode(idx, 8);
    parts.push(new Uint8Array([8]));
    for (let i = 0; i < lzw.length; i += 255) {
      const sub = lzw.subarray(i, Math.min(i + 255, lzw.length));
      parts.push(new Uint8Array([sub.length]));
      parts.push(sub);
    }
    parts.push(new Uint8Array([0]));
  }
  parts.push(new Uint8Array([0x3B]));
  return new Blob(parts, { type: "image/gif" });
}

// ZIP writer (stored / no compression, lossless)
function makeZip(files) {
  const enc = new TextEncoder();
  const chunks = [];
  const central = [];
  let offset = 0;
  const now = new Date();
  const dosTime = (now.getHours() << 11) | (now.getMinutes() << 5) | (now.getSeconds() >> 1);
  const dosDate = ((now.getFullYear() - 1980) << 9) | ((now.getMonth() + 1) << 5) | now.getDate();
  for (const f of files) {
    const nameB = enc.encode(f.name);
    const crc = crc32(f.data);
    const lh = new Uint8Array(30 + nameB.length);
    const dv = new DataView(lh.buffer);
    dv.setUint32(0, 0x04034b50, true);
    dv.setUint16(4, 20, true);
    dv.setUint16(8, 0, true); // stored
    dv.setUint16(10, dosTime, true); dv.setUint16(12, dosDate, true);
    dv.setUint32(14, crc, true);
    dv.setUint32(18, f.data.length, true); dv.setUint32(22, f.data.length, true);
    dv.setUint16(26, nameB.length, true);
    lh.set(nameB, 30);
    chunks.push(lh, f.data);
    central.push({ nameB, crc, size: f.data.length, offset });
    offset += lh.length + f.data.length;
  }
  const cdStart = offset;
  for (const c of central) {
    const ch = new Uint8Array(46 + c.nameB.length);
    const dv = new DataView(ch.buffer);
    dv.setUint32(0, 0x02014b50, true);
    dv.setUint16(4, 20, true); dv.setUint16(6, 20, true);
    dv.setUint16(12, dosTime, true); dv.setUint16(14, dosDate, true);
    dv.setUint32(16, c.crc, true);
    dv.setUint32(20, c.size, true); dv.setUint32(24, c.size, true);
    dv.setUint16(28, c.nameB.length, true);
    dv.setUint32(42, c.offset, true);
    ch.set(c.nameB, 46);
    chunks.push(ch);
    offset += ch.length;
  }
  const eocd = new Uint8Array(22);
  const dv2 = new DataView(eocd.buffer);
  dv2.setUint32(0, 0x06054b50, true);
  dv2.setUint16(8, central.length, true); dv2.setUint16(10, central.length, true);
  dv2.setUint32(12, offset - cdStart, true); dv2.setUint32(16, cdStart, true);
  chunks.push(eocd);
  return new Blob(chunks, { type: "application/zip" });
}

// ZIP reader (stored + deflate)
async function unzip(blob) {
  const buf = new Uint8Array(await blob.arrayBuffer());
  const dv = new DataView(buf.buffer);
  let eocd = -1;
  for (let i = buf.length - 22; i >= Math.max(0, buf.length - 65558); i--) {
    if (dv.getUint32(i, true) === 0x06054b50) { eocd = i; break; }
  }
  if (eocd < 0) throw new Error("Not a valid ZIP file");
  const count = dv.getUint16(eocd + 10, true);
  let p = dv.getUint32(eocd + 16, true);
  const dec = new TextDecoder();
  const files = [];
  for (let i = 0; i < count; i++) {
    if (p + 46 > buf.length || dv.getUint32(p, true) !== 0x02014b50) break;
    const method = dv.getUint16(p + 10, true);
    const compSize = dv.getUint32(p + 20, true);
    const nameLen = dv.getUint16(p + 28, true);
    const extraLen = dv.getUint16(p + 30, true);
    const commLen = dv.getUint16(p + 32, true);
    const lho = dv.getUint32(p + 42, true);
    const name = dec.decode(buf.subarray(p + 46, p + 46 + nameLen));
    p += 46 + nameLen + extraLen + commLen;
    if (name.endsWith("/")) continue;
    if (lho + 30 > buf.length) continue;
    const lnLen = dv.getUint16(lho + 26, true);
    const leLen = dv.getUint16(lho + 28, true);
    const dataStart = lho + 30 + lnLen + leLen;
    const raw = buf.subarray(dataStart, dataStart + compSize);
    let data;
    try {
      if (method === 0) data = raw;
      else if (method === 8) data = await inflateRaw(raw);
      else continue;
    } catch (e) { continue; }
    files.push({ name: name.split("/").pop(), data });
  }
  return files;
}

// ---------------- IndexedDB ----------------

const DB_NAME = "pixel-studio-db";
let dbPromise = null;
function openDb() {
  if (dbPromise) return dbPromise;
  dbPromise = new Promise((res, rej) => {
    const req = indexedDB.open(DB_NAME, 1);
    req.onupgradeneeded = () => {
      const db = req.result;
      if (!db.objectStoreNames.contains("projects")) db.createObjectStore("projects", { keyPath: "id" });
      if (!db.objectStoreNames.contains("assets")) db.createObjectStore("assets", { keyPath: "id" });
    };
    req.onsuccess = () => res(req.result);
    req.onerror = () => rej(req.error);
  });
  return dbPromise;
}
async function idbPut(store, val) {
  const db = await openDb();
  return new Promise((res, rej) => {
    const tx = db.transaction(store, "readwrite");
    tx.objectStore(store).put(val);
    tx.oncomplete = res; tx.onerror = () => rej(tx.error);
  });
}
async function idbGet(store, key) {
  const db = await openDb();
  return new Promise((res, rej) => {
    const tx = db.transaction(store, "readonly");
    const r = tx.objectStore(store).get(key);
    r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error);
  });
}
async function idbAll(store) {
  const db = await openDb();
  return new Promise((res, rej) => {
    const tx = db.transaction(store, "readonly");
    const r = tx.objectStore(store).getAll();
    r.onsuccess = () => res(r.result || []); r.onerror = () => rej(r.error);
  });
}
async function idbDel(store, key) {
  const db = await openDb();
  return new Promise((res, rej) => {
    const tx = db.transaction(store, "readwrite");
    tx.objectStore(store).delete(key);
    tx.oncomplete = res; tx.onerror = () => rej(tx.error);
  });
}

// ---------------- Asset blob / bitmap stores ----------------

const blobStore = new Map();   // assetId -> Blob
const bmpCache = new Map();    // assetId -> ImageBitmap | Promise

async function getBlob(id) {
  if (blobStore.has(id)) return blobStore.get(id);
  const rec = await idbGet("assets", id);
  if (rec && rec.blob) { blobStore.set(id, rec.blob); return rec.blob; }
  throw new Error("Asset data not found: " + id);
}
function getBmp(id) {
  if (bmpCache.has(id)) return Promise.resolve(bmpCache.get(id));
  const p = (async () => {
    const blob = await getBlob(id);
    const bmp = await createImageBitmap(blob);
    bmpCache.set(id, bmp);
    return bmp;
  })();
  bmpCache.set(id, p);
  p.catch(() => bmpCache.delete(id));
  return p;
}
function clearRuntimeStores() { blobStore.clear(); bmpCache.clear(); }

// ---------------- Constants ----------------

const DEFAULT_ANIM_NAMES = ["Idle", "Walk", "Run", "Attack", "Jump", "Hurt", "Death", "Interact", "Sleep"];
const ZOOM_LEVELS = [0.1, 0.25, 0.5, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32];

const BTN = "px-2 py-1 rounded bg-[#2b2d33] hover:bg-[#363941] border border-[#43454d] text-zinc-200 text-xs disabled:opacity-40 disabled:cursor-not-allowed transition-colors";
const BTN_PRIMARY = "px-2.5 py-1 rounded bg-sky-600 hover:bg-sky-500 text-white text-xs disabled:opacity-40 transition-colors";
const BTN_GHOST = "px-2 py-1 rounded hover:bg-[#2e3037] text-zinc-300 text-xs disabled:opacity-40 transition-colors";
const INPUT_CLS = "bg-[#18191c] border border-[#3c3e45] rounded px-2 py-1 text-xs text-zinc-200 outline-none focus:border-sky-500 w-full";

// ---------------- Small UI components ----------------

function Icon({ path, size = 14, className = "" }) {
  return (
    <svg width={size} height={size} viewBox="0 0 24 24" fill="currentColor" className={className} aria-hidden="true">
      <path d={path} />
    </svg>
  );
}
const IC = {
  play: "M8 5v14l11-7z",
  pause: "M6 5h4v14H6zM14 5h4v14h-4z",
  stop: "M6 6h12v12H6z",
  first: "M6 6h2v12H6zM20 6l-9 6 9 6z",
  prev: "M7 6h2v12H7zM17 6l-8 6 8 6z",
  next: "M15 6h2v12h-2zM7 6l8 6-8 6z",
  last: "M16 6h2v12h-2zM4 6l9 6-9 6z",
  loop: "M17 4l4 4-4 4V9.5H8.5a2.5 2.5 0 0 0-2.5 2.5H4a4.5 4.5 0 0 1 4.5-4.5H17V4zM7 20l-4-4 4-4v2.5h8.5a2.5 2.5 0 0 0 2.5-2.5h2a4.5 4.5 0 0 1-4.5 4.5H7V20z",
  undo: "M12 5V1L5 8l7 7v-4.1c3.3.4 5.9 2.7 6.9 6.1H21c-1-5.1-4.6-9-9-9z",
  redo: "M12 5V1l7 7-7 7v-4.1C8.7 11.4 6.1 13.7 5.1 17H3c1-5.1 4.6-9 9-9z",
  plus: "M11 5h2v6h6v2h-6v6h-2v-6H5v-2h6z",
  trash: "M9 3h6l1 2h4v2H4V5h4zM6 9h12l-1 12H7L6 9z",
  copy: "M8 3h10a1 1 0 0 1 1 1v11h-2V5H8V3zM5 7h10a1 1 0 0 1 1 1v12a1 1 0 0 1-1 1H5a1 1 0 0 1-1-1V8a1 1 0 0 1 1-1z",
  upload: "M12 3l5 5h-3v7h-4V8H7l5-5zM5 18h14v2H5v-2z",
  folder: "M3 5h6l2 2h10v12H3V5z",
  grid: "M3 3h8v8H3V3zm10 0h8v8h-8V3zM3 13h8v8H3v-8zm10 0h8v8h-8v-8z",
  eye: "M12 5c5 0 9 4.5 10 7-1 2.5-5 7-10 7S3 14.5 2 12c1-2.5 5-7 10-7zm0 3a4 4 0 1 0 0 8 4 4 0 0 0 0-8z",
  download: "M12 16l-5-5h3V4h4v7h3l-5 5zM5 18h14v2H5v-2z",
  gear: "M12 8a4 4 0 1 0 0 8 4 4 0 0 0 0-8zm9 4l-2.1-.6a7 7 0 0 0-.6-1.5l1.1-1.9-1.4-1.4-1.9 1.1a7 7 0 0 0-1.5-.6L14 5h-4l-.6 2.1a7 7 0 0 0-1.5.6L6 6.6 4.6 8l1.1 1.9a7 7 0 0 0-.6 1.5L3 12l2.1.6a7 7 0 0 0 .6 1.5L4.6 16 6 17.4l1.9-1.1c.5.3 1 .5 1.5.6L10 19h4l.6-2.1c.5-.1 1-.3 1.5-.6l1.9 1.1 1.4-1.4-1.1-1.9c.3-.5.5-1 .6-1.5L21 12z",
  reverse: "M8 5v14l11-7L8 5zM6 5h2v14H6V5z",
  film: "M4 4h16v16H4V4zm2 2v3h3V6H6zm9 0v3h3V6h-3zM6 11v2h12v-2H6zm0 4v3h3v-3H6zm9 0v3h3v-3h-3z",
};

function IconBtn({ icon, title, onClick, disabled, active, className = "" }) {
  return (
    <button title={title} onClick={onClick} disabled={disabled}
      className={`p-1.5 rounded ${active ? "bg-sky-600/30 text-sky-300 border border-sky-700" : "hover:bg-[#2e3037] text-zinc-300 border border-transparent"} disabled:opacity-30 disabled:cursor-not-allowed transition-colors ${className}`}>
      <Icon path={icon} />
    </button>
  );
}

function NumInput({ value, onChange, min, max, step = 1, className = "", disabled }) {
  return (
    <input type="number" value={value} min={min} max={max} step={step} disabled={disabled}
      onChange={e => { const v = parseFloat(e.target.value); if (!isNaN(v)) onChange(v); }}
      className={`${INPUT_CLS} ${className}`} />
  );
}

function Toggle({ checked, onChange, label }) {
  return (
    <label className="flex items-center gap-2 cursor-pointer select-none text-xs text-zinc-300">
      <span onClick={() => onChange(!checked)}
        className={`w-8 h-[18px] rounded-full relative transition-colors ${checked ? "bg-sky-600" : "bg-[#3c3e45]"}`}>
        <span className={`absolute top-[2px] w-[14px] h-[14px] rounded-full bg-white transition-all ${checked ? "left-[16px]" : "left-[2px]"}`} />
      </span>
      <span onClick={() => onChange(!checked)}>{label}</span>
    </label>
  );
}

function Section({ title, children, right }) {
  return (
    <div className="border-b border-[#2c2d31]">
      <div className="flex items-center justify-between px-3 pt-2.5 pb-1">
        <div className="text-[10px] uppercase tracking-wider text-zinc-500 font-semibold">{title}</div>
        {right}
      </div>
      <div className="px-3 pb-3 space-y-2">{children}</div>
    </div>
  );
}

function Modal({ title, onClose, children, width = "w-[480px]", footer }) {
  return (
    <div className="fixed inset-0 z-[100] bg-black/60 flex items-center justify-center p-4" onMouseDown={e => { if (e.target === e.currentTarget) onClose(); }}>
      <div className={`${width} max-w-full max-h-[88vh] flex flex-col bg-[#222327] border border-[#3c3e45] rounded-lg shadow-2xl`}>
        <div className="flex items-center justify-between px-4 py-2.5 border-b border-[#33353b]">
          <div className="text-sm font-semibold text-zinc-100">{title}</div>
          <button onClick={onClose} className="text-zinc-400 hover:text-white text-lg leading-none px-1">×</button>
        </div>
        <div className="p-4 overflow-y-auto flex-1">{children}</div>
        {footer && <div className="px-4 py-3 border-t border-[#33353b] flex justify-end gap-2">{footer}</div>}
      </div>
    </div>
  );
}

function PromptModal({ title, label, initial, type = "text", onSubmit, onClose }) {
  const [val, setVal] = useState(String(initial));
  const inputRef = useRef(null);
  useEffect(() => { if (inputRef.current) { inputRef.current.focus(); inputRef.current.select(); } }, []);
  const submit = () => { if (type === "number") { const n = parseFloat(val); if (!isNaN(n)) onSubmit(n); } else if (val.trim()) onSubmit(val.trim()); };
  return (
    <Modal title={title} onClose={onClose} width="w-[360px]" footer={
      <>
        <button className={BTN} onClick={onClose}>Cancel</button>
        <button className={BTN_PRIMARY} onClick={submit}>OK</button>
      </>
    }>
      <div className="space-y-2">
        <div className="text-xs text-zinc-400">{label}</div>
        <input ref={inputRef} className={INPUT_CLS} type={type === "number" ? "number" : "text"} value={val}
          onChange={e => setVal(e.target.value)} onKeyDown={e => { if (e.key === "Enter") submit(); }} />
      </div>
    </Modal>
  );
}

function Toasts({ toasts }) {
  return (
    <div className="fixed bottom-4 right-4 z-[200] space-y-2">
      {toasts.map(t => (
        <div key={t.id} className={`px-3 py-2 rounded shadow-lg border text-xs max-w-xs ${t.type === "error" ? "bg-red-950 border-red-800 text-red-200" : t.type === "warn" ? "bg-amber-950 border-amber-800 text-amber-200" : "bg-[#26333d] border-sky-800 text-sky-100"}`}>
          {t.msg}
        </div>
      ))}
    </div>
  );
}

// Sprite thumbnail: draws the asset contain-fit into a square canvas, pixel perfect.
function Thumb({ assetId, size = 56, onClick, className = "" }) {
  const ref = useRef(null);
  useEffect(() => {
    let alive = true;
    (async () => {
      try {
        const bmp = await getBmp(assetId);
        if (!alive || !ref.current) return;
        const c = ref.current;
        c.width = size; c.height = size;
        const g = c.getContext("2d");
        g.imageSmoothingEnabled = false;
        g.clearRect(0, 0, size, size);
        const s = Math.min(size / bmp.width, size / bmp.height);
        const w = Math.max(1, Math.round(bmp.width * s));
        const h = Math.max(1, Math.round(bmp.height * s));
        g.drawImage(bmp, Math.round((size - w) / 2), Math.round((size - h) / 2), w, h);
      } catch (e) { /* asset unavailable */ }
    })();
    return () => { alive = false; };
  }, [assetId, size]);
  return <canvas ref={ref} onClick={onClick} style={{ width: size, height: size }} className={`block bg-[#232428] ${className}`} />;
}

// ---------------- Asset Browser (left sidebar) ----------------

function AssetBrowser(props) {
  const { project, selAssets, setSelAssets, onFiles, sort, setSort, search, setSearch,
    grouped, setGrouped, activeFolder, setActiveFolder, onAddToAnimation, onDeleteAssets,
    onDuplicateAssets, onRenameAsset, onMoveAssets, onOpenSheetImporter, toast } = props;

  const fileRef = useRef(null);
  const dragPos = useRef(null); // {overId, before}

  const folders = project.folders || [];
  const assets = useMemo(() => {
    const cmp = makeCmp(sort);
    let list = project.assets.filter(a => !activeFolder || (a.folderId || "") === activeFolder);
    if (search.trim()) {
      const q = search.trim().toLowerCase();
      list = list.filter(a => a.name.toLowerCase().includes(q));
    }
    return [...list].sort(cmp);
  }, [project.assets, sort, search, activeFolder]);

  const groups = useMemo(() => {
    if (!grouped) return null;
    const map = new Map();
    for (const a of assets) {
      const g = a.group || groupOf(a.name);
      if (!map.has(g)) map.set(g, []);
      map.get(g).push(a);
    }
    return [...map.entries()];
  }, [assets, grouped]);

  const clickAsset = (e, id) => {
    if (e.shiftKey && selAssets.size > 0) {
      const ids = assets.map(a => a.id);
      const last = ids.indexOf([...selAssets][selAssets.size - 1]);
      const cur = ids.indexOf(id);
      if (last >= 0 && cur >= 0) {
        const [s, t] = [Math.min(last, cur), Math.max(last, cur)];
        const next = new Set(selAssets);
        for (let i = s; i <= t; i++) next.add(ids[i]);
        setSelAssets(next);
        return;
      }
    }
    if (e.ctrlKey || e.metaKey) {
      const next = new Set(selAssets);
      if (next.has(id)) next.delete(id); else next.add(id);
      setSelAssets(next);
    } else {
      setSelAssets(new Set([id]));
    }
  };

  const reorder = (targetId, before) => {
    if (sort !== "upload") { toast("Switch sort to 'Upload order' to rearrange manually", "warn"); return; }
    const ids = assets.map(a => a.id);
    const moving = [...selAssets].filter(id => ids.includes(id));
    if (!moving.length) return;
    props.onReorderAssets(moving, targetId, before);
  };

  const selArr = assets.filter(a => selAssets.has(a.id));

  const card = (a) => {
    const selected = selAssets.has(a.id);
    return (
      <div key={a.id} draggable
        onDragStart={e => { e.dataTransfer.setData("text/asset", a.id); e.dataTransfer.effectAllowed = "copyMove"; }}
        onDragOver={e => { if (dragPos.current) e.preventDefault(); }}
        onDrop={e => {
          const src = e.dataTransfer.getData("text/asset");
          if (src && src !== a.id) {
            e.preventDefault(); e.stopPropagation();
            const r = e.currentTarget.getBoundingClientRect();
            reorder(a.id, (e.clientY - r.top) < r.height / 2);
          }
        }}
        onClick={(e) => { e.stopPropagation(); clickAsset(e, a.id); }}
        onDoubleClick={() => onRenameAsset(a)}
        className={`p-1 rounded border cursor-pointer transition-colors ${selected ? "border-sky-500 bg-sky-500/10" : "border-transparent hover:border-[#45474f] bg-[#1f2024]"}`}>
        <Thumb assetId={a.id} size={64} className="rounded w-full" />
        <div className="mt-1 text-[11px] text-zinc-300 truncate" title={a.name}>{a.name}</div>
        <div className="text-[10px] text-zinc-500">{a.w}×{a.h}</div>
      </div>
    );
  };

  return (
    <div className="w-[286px] shrink-0 border-r border-[#2c2d31] bg-[#1b1c20] flex flex-col min-h-0"
      onDragOver={e => { if (e.dataTransfer.types.includes("Files")) e.preventDefault(); }}
      onDrop={e => {
        if (e.dataTransfer.files && e.dataTransfer.files.length) { e.preventDefault(); onFiles(e.dataTransfer.files); }
      }}>
      <div className="p-2 space-y-2 border-b border-[#2c2d31]">
        <input ref={fileRef} type="file" multiple accept=".png,.jpg,.jpeg,.webp,.gif,.zip" className="hidden"
          onChange={e => { if (e.target.files.length) onFiles(e.target.files); e.target.value = ""; }} />
        <button className={`${BTN} w-full flex items-center justify-center gap-2`} onClick={() => fileRef.current.click()}>
          <Icon path={IC.upload} /> Upload sprites (PNG, JPG, WEBP, GIF, ZIP)
        </button>
        <input className={INPUT_CLS} placeholder="Search assets..." value={search} onChange={e => setSearch(e.target.value)} />
        <div className="flex gap-1">
          <select className={`${INPUT_CLS} flex-1`} value={sort} onChange={e => setSort(e.target.value)} title="Sort order">
            {SORTS.map(s => <option key={s.id} value={s.id}>{s.label}</option>)}
          </select>
          <IconBtn icon={IC.folder} title="Group by name" active={grouped} onClick={() => setGrouped(!grouped)} />
        </div>
        <div className="flex flex-wrap gap-1">
          <button onClick={() => setActiveFolder(null)} className={`px-2 py-0.5 rounded text-[11px] border ${!activeFolder ? "bg-sky-600/25 border-sky-700 text-sky-200" : "border-[#3c3e45] text-zinc-400 hover:bg-[#2a2c31]"}`}>All</button>
          {folders.map(f => (
            <button key={f.id} onClick={() => setActiveFolder(f.id === activeFolder ? null : f.id)}
              className={`px-2 py-0.5 rounded text-[11px] border ${f.id === activeFolder ? "bg-sky-600/25 border-sky-700 text-sky-200" : "border-[#3c3e45] text-zinc-400 hover:bg-[#2a2c31]"}`}>
              {f.name}
            </button>
          ))}
          <button onClick={props.onNewFolder} className="px-2 py-0.5 rounded text-[11px] border border-dashed border-[#3c3e45] text-zinc-500 hover:text-zinc-300" title="New folder">+ Folder</button>
        </div>
        <button className={`${BTN_PRIMARY} w-full`} disabled={!selAssets.size || !props.activeAnim}
          onClick={onAddToAnimation} title="Append selected sprites to the active animation timeline">
          + Add selected ({selAssets.length}) to timeline
        </button>
      </div>

      <div className="flex-1 overflow-y-auto p-2" onClick={() => setSelAssets(new Set())}>
        {!assets.length && (
          <div className="text-center text-zinc-500 text-xs py-8 px-2 leading-relaxed">
            No sprites yet.<br />Upload files or drop them here.<br />
            <span className="text-zinc-600">ZIP archives and GIFs are unpacked automatically.</span>
          </div>
        )}
        {groups ? (
          groups.map(([gname, list]) => (
            <div key={gname} className="mb-3">
              <div className="flex items-center justify-between mb-1 px-0.5">
                <span className="text-[11px] font-semibold text-zinc-400 truncate" title={gname}>{gname} <span className="text-zinc-600">({list.length})</span></span>
                <button className="text-[10px] text-sky-400 hover:text-sky-300" onClick={(e) => { e.stopPropagation(); setSelAssets(new Set(list.map(a => a.id))); }}>select all</button>
              </div>
              <div className="grid grid-cols-3 gap-1">{list.map(card)}</div>
            </div>
          ))
        ) : (
          <div className="grid grid-cols-3 gap-1">{assets.map(card)}</div>
        )}
      </div>

      {selArr.length > 0 && (
        <div className="border-t border-[#2c2d31] p-2 space-y-1.5 bg-[#1e1f23]">
          <div className="text-[11px] text-zinc-400">{selArr.length} selected</div>
          <div className="flex flex-wrap gap-1">
            <button className={BTN} onClick={() => selArr[0] && onRenameAsset(selArr[0])}>Rename</button>
            <button className={BTN} onClick={onDuplicateAssets}>Duplicate</button>
            <button className={BTN} onClick={() => onOpenSheetImporter(selArr[0])} disabled={selArr.length !== 1} title="Slice this sprite sheet">Slice sheet</button>
            <button className={`${BTN} text-red-300 hover:bg-red-900/40`} onClick={onDeleteAssets}>Delete</button>
          </div>
          {folders.length > 0 && (
            <select className={INPUT_CLS} value="" onChange={e => { if (e.target.value !== "") onMoveAssets(selArr.map(a => a.id), e.target.value); }}>
              <option value="">Move to folder...</option>
              {folders.map(f => <option key={f.id} value={f.id}>{f.name}</option>)}
              <option value="__none">No folder</option>
            </select>
          )}
        </div>
      )}
    </div>
  );
}

// ---------------- Stage (main canvas) ----------------

function makeChecker(ctx, size, c1, c2) {
  const c = document.createElement("canvas");
  c.width = c.height = size * 2;
  const g = c.getContext("2d");
  g.fillStyle = c1; g.fillRect(0, 0, size * 2, size * 2);
  g.fillStyle = c2; g.fillRect(0, 0, size, size); g.fillRect(size, size, size, size);
  return ctx.createPattern(c, "repeat");
}

const tintCache = new Map(); // key -> canvas
async function getTinted(assetId, color) {
  const key = assetId + "|" + color;
  if (tintCache.has(key)) return tintCache.get(key);
  const bmp = await getBmp(assetId);
  const c = document.createElement("canvas");
  c.width = bmp.width; c.height = bmp.height;
  const g = c.getContext("2d");
  g.drawImage(bmp, 0, 0);
  g.globalCompositeOperation = "source-in";
  g.fillStyle = color;
  g.fillRect(0, 0, c.width, c.height);
  tintCache.set(key, c);
  return c;
}

function Stage({ project, anim, frameIdx, settings, selAssets, compare, setView, view }) {
  const wrapRef = useRef(null);
  const canvasRef = useRef(null);
  const [size, setSize] = useState({ w: 800, h: 500 });
  const patternRef = useRef(null);
  const panRef = useRef(null);
  const drawSeq = useRef(0);
  const spaceDown = useRef(false);

  useEffect(() => {
    const el = wrapRef.current;
    if (!el) return;
    const ro = new ResizeObserver(() => {
      setSize({ w: el.clientWidth, h: el.clientHeight });
    });
    ro.observe(el);
    return () => ro.disconnect();
  }, []);

  useEffect(() => {
    const kd = e => { if (e.code === "Space") spaceDown.current = true; };
    const ku = e => { if (e.code === "Space") spaceDown.current = false; };
    window.addEventListener("keydown", kd); window.addEventListener("keyup", ku);
    return () => { window.removeEventListener("keydown", kd); window.removeEventListener("keyup", ku); };
  }, []);

  // Native non-passive wheel listener for zoom (React onWheel is passive)
  const zoomFnRef = useRef(null);
  useEffect(() => {
    const c = canvasRef.current;
    if (!c || !zoomFnRef.current) return;
    const handler = (e) => { e.preventDefault(); zoomFnRef.current(e); };
    c.addEventListener("wheel", handler, { passive: false });
    return () => c.removeEventListener("wheel", handler);
  }, []);
  zoomFnRef.current = (e) => {
    const r = canvasRef.current.getBoundingClientRect();
    zoomStep(e.deltaY < 0 ? 1 : -1, { x: e.clientX - r.left, y: e.clientY - r.top });
  };

  const draw = useCallback(async () => {
    const c = canvasRef.current;
    if (!c) return;
    const dpr = window.devicePixelRatio || 1;
    const W = Math.max(1, size.w), H = Math.max(1, size.h);
    if (c.width !== Math.round(W * dpr) || c.height !== Math.round(H * dpr)) {
      c.width = Math.round(W * dpr); c.height = Math.round(H * dpr);
      patternRef.current = null;
    }
    const g = c.getContext("2d");
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.imageSmoothingEnabled = false;
    if (!patternRef.current) patternRef.current = makeChecker(g, settings.checkerSize || 8, "#24262b", "#2c2e34");
    g.fillStyle = settings.checker ? patternRef.current : settings.bg;
    g.fillRect(0, 0, W, H);

    const seq = ++drawSeq.current;

    // A/B compare mode: side-by-side of the two first selected library sprites
    if (compare && selAssets.size >= 2) {
      const ids = [...selAssets].slice(0, 2);
      try {
        const bmps = await Promise.all(ids.map(id => getBmp(id)));
        if (seq !== drawSeq.current) return;
        const fit = Math.min((W / 2 - 40) / Math.max(bmps[0].width, 1), (H - 80) / Math.max(bmps[0].height, 1),
          (W / 2 - 40) / Math.max(bmps[1].width, 1), (H - 80) / Math.max(bmps[1].height, 1));
        bmps.forEach((bmp, i) => {
          const dw = bmp.width * fit, dh = bmp.height * fit;
          const x = Math.round(W * (i === 0 ? 0.25 : 0.75) - dw / 2);
          const y = Math.round(H / 2 - dh / 2);
          g.drawImage(bmp, x, y, dw, dh);
          g.fillStyle = i === 0 ? "#67e8f9" : "#fca5a5";
          g.font = "bold 12px monospace";
          g.fillText(i === 0 ? "A" : "B", x, y - 6);
          g.fillText(bmp.width + "x" + bmp.height, x, y + dh + 14);
        });
        g.fillStyle = "#71717a";
        g.font = "11px monospace";
        g.fillText("A/B compare (first two selected sprites)", 10, 16);
      } catch (e) { /* ignore */ }
      return;
    }

    if (!anim || !anim.frames.length) {
      g.fillStyle = "#52525b";
      g.font = "13px monospace";
      g.textAlign = "center";
      g.fillText("No frames in this animation. Select sprites on the left and click 'Add selected to timeline'.", W / 2, H / 2);
      g.textAlign = "left";
      return;
    }

    const idx = clamp(frameIdx, 0, anim.frames.length - 1);
    const frame = anim.frames[idx];
    let bmp;
    try { bmp = await getBmp(frame.assetId); } catch (e) { return; }
    if (seq !== drawSeq.current) return;

    const z = view.zoom;
    const dw = bmp.width * z, dh = bmp.height * z;
    const cx = (W - dw) / 2 + view.panX, cy = (H - dh) / 2 + view.panY;
    const x = z >= 1 ? Math.round(cx + (frame.ox || 0) * z) : cx + (frame.ox || 0) * z;
    const y = z >= 1 ? Math.round(cy + (frame.oy || 0) * z) : cy + (frame.oy || 0) * z;

    // Onion skin
    if (settings.onion) {
      const n = anim.frames.length;
      for (let k = 1; k <= (settings.onionFrames || 1); k++) {
        const alpha = (settings.onionOpacity || 0.35) / k;
        if (settings.onionPrev && idx - k >= 0) {
          try {
            const t = await getTinted(anim.frames[idx - k].assetId, "#ef4444");
            if (seq !== drawSeq.current) return;
            g.globalAlpha = alpha;
            g.drawImage(t, Math.round(cx + (anim.frames[idx - k].ox || 0) * z), Math.round(cy + (anim.frames[idx - k].oy || 0) * z), dw, dh);
          } catch (e) { }
        }
        if (settings.onionNext && idx + k < n) {
          try {
            const t = await getTinted(anim.frames[idx + k].assetId, "#22d3ee");
            if (seq !== drawSeq.current) return;
            g.globalAlpha = alpha;
            g.drawImage(t, Math.round(cx + (anim.frames[idx + k].ox || 0) * z), Math.round(cy + (anim.frames[idx + k].oy || 0) * z), dw, dh);
          } catch (e) { }
        }
      }
      g.globalAlpha = 1;
    }

    g.drawImage(bmp, x, y, dw, dh);

    // Grid
    if (settings.grid) {
      const step = Math.max(1, (settings.gridSize || 16) * z);
      if (step >= 4) {
        g.strokeStyle = "rgba(255,255,255,0.09)";
        g.lineWidth = 1;
        g.beginPath();
        for (let gx = x % step; gx < W; gx += step) { g.moveTo(Math.round(gx) + 0.5, 0); g.lineTo(Math.round(gx) + 0.5, H); }
        for (let gy = y % step; gy < H; gy += step) { g.moveTo(0, Math.round(gy) + 0.5); g.lineTo(W, Math.round(gy) + 0.5); }
        g.stroke();
        g.strokeStyle = "rgba(56,189,248,0.35)";
        g.strokeRect(x + 0.5, y + 0.5, dw, dh);
      }
    }

    // Resolution label
    g.fillStyle = "#a1a1aa";
    g.font = "11px monospace";
    g.fillText(`${bmp.width} × ${bmp.height} px original  |  frame ${idx + 1}/${anim.frames.length}`, 10, H - 10);
  }, [anim, frameIdx, settings, view, size, compare, selAssets]);

  useEffect(() => { draw(); }, [draw]);

  const zoomTo = (z, anchor) => {
    const W = size.w, H = size.h;
    const z2 = clamp(z, 0.05, 32);
    if (anchor) {
      const px = (anchor.x - W / 2 - view.panX) / view.zoom;
      const py = (anchor.y - H / 2 - view.panY) / view.zoom;
      setView({ zoom: z2, panX: anchor.x - W / 2 - px * z2, panY: anchor.y - H / 2 - py * z2 });
    } else {
      setView({ zoom: z2, panX: view.panX, panY: view.panY });
    }
  };

  const zoomStep = (dir, anchor) => {
    let zi = ZOOM_LEVELS.findIndex(l => l >= view.zoom - 0.001);
    if (zi < 0) zi = ZOOM_LEVELS.length - 1;
    const next = clamp(zi + dir, 0, ZOOM_LEVELS.length - 1);
    zoomTo(ZOOM_LEVELS[next], anchor);
  };

  const fitToScreen = () => {
    if (!anim || !anim.frames.length) return;
    const frame = anim.frames[clamp(frameIdx, 0, anim.frames.length - 1)];
    getBmp(frame.assetId).then(bmp => {
      const z = clamp(Math.min((size.w - 80) / bmp.width, (size.h - 80) / bmp.height), 0.05, 32);
      setView({ zoom: z, panX: 0, panY: 0 });
    }).catch(() => { });
  };

  const onPointerDown = (e) => {
    if (e.button === 1 || spaceDown.current || e.button === 2) {
      panRef.current = { x: e.clientX, y: e.clientY, panX: view.panX, panY: view.panY };
      e.currentTarget.setPointerCapture(e.pointerId);
      e.preventDefault();
    }
  };
  const onPointerMove = (e) => {
    if (panRef.current) {
      setView({ zoom: view.zoom, panX: panRef.current.panX + (e.clientX - panRef.current.x), panY: panRef.current.panY + (e.clientY - panRef.current.y) });
    }
  };
  const onPointerUp = () => { panRef.current = null; };

  return (
    <div ref={wrapRef} className="relative flex-1 min-h-0 bg-[#141518] overflow-hidden">
      <canvas ref={canvasRef} style={{ width: "100%", height: "100%", cursor: "crosshair" }}
        onPointerDown={onPointerDown} onPointerMove={onPointerMove}
        onPointerUp={onPointerUp} onPointerCancel={onPointerUp}
        onContextMenu={e => e.preventDefault()} />
      <div className="absolute top-2 right-2 flex items-center gap-1 bg-[#1e1f23]/90 border border-[#3c3e45] rounded px-1.5 py-1">
        <button className={`${BTN_GHOST} px-2 text-sm`} title="Zoom out" onClick={() => zoomStep(-1)}>−</button>
        <button className="text-xs text-zinc-300 w-12 text-center hover:text-white" title="Reset to 100%" onClick={() => zoomTo(1)}>{Math.round(view.zoom * 100)}%</button>
        <button className={`${BTN_GHOST} px-2 text-sm`} title="Zoom in" onClick={() => zoomStep(1)}>+</button>
        <button className={`${BTN_GHOST} text-[11px]`} onClick={fitToScreen} title="Fit to screen">Fit</button>
        <button className={`${BTN_GHOST} text-[11px]`} onClick={() => zoomTo(1)} title="Actual size">1:1</button>
      </div>
      {compare && <div className="absolute top-2 left-2 text-[11px] bg-amber-900/70 border border-amber-700 text-amber-200 rounded px-2 py-1">A/B Compare mode: select 2 sprites in the library</div>}
    </div>
  );
}

// ---------------- Frame duration helper ----------------

function frameDur(anim, i) {
  const f = anim.frames[i];
  return (f && f.duration) ? f.duration : Math.round(1000 / (anim.fps || 12));
}

// ---------------- Timeline (bottom) ----------------

function Timeline(props) {
  const { project, anim, activeAnimId, frameIdx, setFrameIdx, playing, setPlaying,
    tlSel, setTlSel, mutate, toast, setPrompt, clipboardRef, setClipboardVer, onionOn, setOnionOn } = props;
  const stripRef = useRef(null);
  const dropIdx = useRef(null);
  const [dropAt, setDropAt] = useState(null);

  if (!anim) {
    return (
      <div className="h-[190px] shrink-0 border-t border-[#2c2d31] bg-[#1b1c20] flex items-center justify-center text-zinc-500 text-xs">
        No animation selected. Create one with the + button.
      </div>
    );
  }

  const n = anim.frames.length;

  const selectFrame = (e, fid, i) => {
    setFrameIdx(i);
    if (e.shiftKey && tlSel.size > 0) {
      const ids = anim.frames.map(f => f.id);
      const last = ids.indexOf([...tlSel][tlSel.size - 1]);
      if (last >= 0) {
        const [s, t] = [Math.min(last, i), Math.max(last, i)];
        const next = new Set();
        for (let k = s; k <= t; k++) next.add(ids[k]);
        setTlSel(next);
        return;
      }
    }
    if (e.ctrlKey || e.metaKey) {
      const next = new Set(tlSel);
      if (next.has(fid)) next.delete(fid); else next.add(fid);
      setTlSel(next);
    } else {
      setTlSel(new Set([fid]));
    }
  };

  const addFrames = () => {
    const selAssets = props.selAssets;
    if (selAssets.size) {
      const ordered = [...project.assets].sort(makeCmp(props.sort)).filter(a => selAssets.has(a.id));
      mutate(p => {
        const a = p.animations.find(x => x.id === activeAnimId);
        for (const asset of ordered) a.frames.push({ id: uid(), assetId: asset.id, duration: 0, ox: 0, oy: 0 });
      });
      toast(`Added ${ordered.length} frame(s) to ${anim.name}`);
    } else if (n > 0) {
      mutate(p => {
        const a = p.animations.find(x => x.id === activeAnimId);
        const src = a.frames[clamp(frameIdx, 0, a.frames.length - 1)];
        a.frames.splice(frameIdx + 1, 0, { id: uid(), assetId: src.assetId, duration: src.duration, ox: src.ox, oy: src.oy });
      });
    } else {
      toast("Select sprites in the library first", "warn");
    }
  };

  const deleteFrames = () => {
    if (!tlSel.size) return;
    mutate(p => {
      const a = p.animations.find(x => x.id === activeAnimId);
      a.frames = a.frames.filter(f => !tlSel.has(f.id));
    });
    setTlSel(new Set());
    setFrameIdx(0);
  };

  const duplicateFrames = () => {
    if (!tlSel.size) return;
    mutate(p => {
      const a = p.animations.find(x => x.id === activeAnimId);
      const copies = a.frames.filter(f => tlSel.has(f.id)).map(f => ({ ...f, id: uid() }));
      const lastIdx = a.frames.reduce((acc, f, i) => tlSel.has(f.id) ? i : acc, -1);
      a.frames.splice(lastIdx + 1, 0, ...copies);
    });
  };

  const copyFrames = () => {
    if (!tlSel.size) return;
    clipboardRef.current = anim.frames.filter(f => tlSel.has(f.id)).map(f => ({ assetId: f.assetId, duration: f.duration, ox: f.ox, oy: f.oy }));
    setClipboardVer(v => v + 1);
    toast(`Copied ${clipboardRef.current.length} frame(s)`);
  };

  const pasteFrames = () => {
    if (!clipboardRef.current || !clipboardRef.current.length) { toast("Clipboard is empty", "warn"); return; }
    mutate(p => {
      const a = p.animations.find(x => x.id === activeAnimId);
      const copies = clipboardRef.current.map(f => ({ ...f, id: uid() }));
      a.frames.splice(frameIdx + 1, 0, ...copies);
    });
  };

  const reverseAnim = () => {
    mutate(p => { p.animations.find(x => x.id === activeAnimId).frames.reverse(); });
  };

  const moveFrames = (movingIds, targetIdx) => {
    mutate(p => {
      const a = p.animations.find(x => x.id === activeAnimId);
      const moving = a.frames.filter(f => movingIds.includes(f.id));
      const rest = a.frames.filter(f => !movingIds.includes(f.id));
      let idx = targetIdx;
      // count how many removed frames were before targetIdx
      const removedBefore = a.frames.slice(0, targetIdx).filter(f => movingIds.includes(f.id)).length;
      idx = idx - removedBefore;
      idx = clamp(idx, 0, rest.length);
      rest.splice(idx, 0, ...moving);
      a.frames = rest;
    });
  };

  const dropFrom = (e, i) => {
    e.preventDefault();
    const assetId = e.dataTransfer.getData("text/asset");
    if (assetId) {
      mutate(p => {
        const a = p.animations.find(x => x.id === activeAnimId);
        a.frames.splice(i, 0, { id: uid(), assetId, duration: 0, ox: 0, oy: 0 });
      });
      setDropAt(null);
      return;
    }
    let movingIds = null;
    try {
      const data = JSON.parse(e.dataTransfer.getData("text/frames"));
      movingIds = data.ids;
    } catch (err) { }
    if (movingIds && movingIds.length) {
      if (!movingIds.includes(anim.frames[Math.min(i, n - 1)]?.id)) {
        moveFrames(movingIds, i);
      }
    }
    setDropAt(null);
  };

  const dragOverFrame = (e, i) => {
    if (e.dataTransfer.types.includes("text/asset") || e.dataTransfer.types.includes("text/frames")) {
      e.preventDefault();
      const r = e.currentTarget.getBoundingClientRect();
      const before = (e.clientX - r.left) < r.width / 2;
      setDropAt(before ? i : i + 1);
    }
  };

  const goFrame = (d) => setFrameIdx(clamp(frameIdx + d, 0, Math.max(0, n - 1)));

  const selectedFrames = anim.frames.filter(f => tlSel.has(f.id));

  return (
    <div className="h-[196px] shrink-0 border-t border-[#2c2d31] bg-[#1b1c20] flex flex-col min-h-0">
      {/* Animation tabs */}
      <div className="flex items-center gap-1 px-2 pt-1.5 overflow-x-auto">
        {project.animations.map(a => (
          <div key={a.id}
            onClick={() => { props.setActiveAnimId(a.id); setTlSel(new Set()); setFrameIdx(0); }}
            onDoubleClick={() => props.onRenameAnim(a)}
            className={`px-3 py-1 rounded-t text-xs cursor-pointer whitespace-nowrap border border-b-0 ${a.id === activeAnimId ? "bg-[#232428] border-[#3c3e45] text-white" : "bg-transparent border-transparent text-zinc-400 hover:text-zinc-200"}`}>
            {a.name} <span className="text-zinc-600">({a.frames.length})</span>
          </div>
        ))}
        <IconBtn icon={IC.plus} title="New animation" onClick={props.onNewAnim} />
        <div className="flex-1" />
        <div className="flex items-center gap-1 pr-1">
          <IconBtn icon={IC.undo} title="Undo (Ctrl+Z)" onClick={props.onUndo} disabled={!props.canUndo} />
          <IconBtn icon={IC.redo} title="Redo (Ctrl+Y)" onClick={props.onRedo} disabled={!props.canRedo} />
        </div>
      </div>

      {/* Transport + tools */}
      <div className="flex items-center gap-1 px-2 py-1.5 border-b border-[#2c2d31] flex-wrap">
        <IconBtn icon={IC.first} title="First frame (Home)" onClick={() => setFrameIdx(0)} />
        <IconBtn icon={IC.prev} title="Previous frame (Left)" onClick={() => goFrame(-1)} />
        {playing
          ? <IconBtn icon={IC.pause} title="Pause (Space)" onClick={() => setPlaying(false)} />
          : <IconBtn icon={IC.play} title="Play (Space)" onClick={() => { if (n) setPlaying(true); }} />}
        <IconBtn icon={IC.stop} title="Stop" onClick={() => { setPlaying(false); setFrameIdx(0); }} />
        <IconBtn icon={IC.next} title="Next frame (Right)" onClick={() => goFrame(1)} />
        <IconBtn icon={IC.last} title="Last frame (End)" onClick={() => setFrameIdx(Math.max(0, n - 1))} />
        <IconBtn icon={IC.loop} title="Loop" active={anim.loop} onClick={() => mutate(p => { p.animations.find(x => x.id === activeAnimId).loop = !anim.loop; })} />
        <div className="w-px h-5 bg-[#3c3e45] mx-1" />
        <span className="text-zinc-500 text-[11px]">FPS</span>
        <input type="number" min={1} max={120} value={anim.fps} className="w-14 bg-[#18191c] border border-[#3c3e45] rounded px-1.5 py-1 text-xs"
          onChange={e => { const v = parseInt(e.target.value); if (v > 0) mutate(p => { p.animations.find(x => x.id === activeAnimId).fps = v; }); }} />
        <div className="w-px h-5 bg-[#3c3e45] mx-1" />
        <button className={BTN} onClick={addFrames} title="Add selected sprites (or duplicate current frame)">+ Frame</button>
        <button className={BTN} onClick={duplicateFrames} disabled={!tlSel.size} title="Duplicate selected (Ctrl+D)">Duplicate</button>
        <button className={BTN} onClick={deleteFrames} disabled={!tlSel.size} title="Delete selected (Del)">Delete</button>
        <button className={BTN} onClick={copyFrames} disabled={!tlSel.size} title="Copy frames (Ctrl+C)">Copy</button>
        <button className={BTN} onClick={pasteFrames} disabled={!props.clipboardSize} title="Paste frames (Ctrl+V)">Paste</button>
        <button className={BTN} onClick={reverseAnim} title="Reverse animation">Reverse</button>
        <div className="flex-1" />
        <span className="text-[11px] text-zinc-500">{frameIdx + 1} / {n} {selectedFrames.length ? `| ${selectedFrames.length} sel` : ""}</span>
        <IconBtn icon={IC.eye} title="Onion skin (O)" active={onionOn} onClick={() => setOnionOn(!onionOn)} />
      </div>

      {/* Frame strip */}
      <div ref={stripRef} className="flex-1 overflow-x-auto overflow-y-hidden flex items-center gap-1 px-2 py-2"
        onDragOver={e => { if (e.dataTransfer.types.includes("text/asset") || e.dataTransfer.types.includes("text/frames")) { e.preventDefault(); setDropAt(n); } }}
        onDrop={e => dropFrom(e, n)}>
        {!n && <div className="text-zinc-600 text-xs px-2">Timeline is empty. Select sprites in the library and click "+ Add selected to timeline", or drag sprites here.</div>}
        {anim.frames.map((f, i) => {
          const selected = tlSel.has(f.id);
          const isCurrent = i === frameIdx;
          return (
            <React.Fragment key={f.id}>
              {dropAt === i && <div className="w-0.5 self-stretch bg-sky-400 rounded" />}
              <div draggable
                onDragStart={e => {
                  const ids = selected ? [...tlSel] : [f.id];
                  e.dataTransfer.setData("text/frames", JSON.stringify({ ids }));
                  e.dataTransfer.effectAllowed = "move";
                }}
                onDragOver={e => dragOverFrame(e, i)}
                onDrop={e => dropFrom(e, i)}
                onClick={e => selectFrame(e, f.id, i)}
                className={`relative shrink-0 rounded border cursor-pointer transition-colors ${isCurrent ? "border-sky-400" : selected ? "border-sky-600" : "border-[#3a3b40] hover:border-[#55575f]"} bg-[#232428]`}>
                <Thumb assetId={f.assetId} size={64} />
                <div className={`absolute top-0 left-0 text-[9px] px-1 rounded-br ${isCurrent ? "bg-sky-500 text-white" : "bg-[#18191c] text-zinc-400"}`}>{i + 1}</div>
                <div className="absolute bottom-0 right-0 text-[9px] px-1 bg-[#18191c] text-amber-300 rounded-tl" title="Duration (ms). 'a' = use animation FPS">
                  {f.duration ? f.duration + "ms" : "a"}
                </div>
              </div>
            </React.Fragment>
          );
        })}
        {dropAt === n && n > 0 && <div className="w-0.5 self-stretch bg-sky-400 rounded" />}
      </div>
    </div>
  );
}

// ---------------- Preview panel ----------------

function PreviewPanel({ anim }) {
  const canvasRef = useRef(null);
  const [playing, setPlaying] = useState(true);
  const [speed, setSpeed] = useState(1);
  const [zoomMode, setZoomMode] = useState("fit");
  const [bg, setBg] = useState("checker");
  const [idx, setIdx] = useState(0);
  const stateRef = useRef({ acc: 0, dir: 1, idx: 0, last: 0 });
  const patternRef = useRef(null);

  useEffect(() => { stateRef.current.idx = 0; stateRef.current.acc = 0; stateRef.current.dir = 1; setIdx(0); }, [anim && anim.id]);

  useEffect(() => {
    let raf;
    const loop = (t) => {
      raf = requestAnimationFrame(loop);
      const c = canvasRef.current;
      if (!c || !anim || !anim.frames.length) return;
      const st = stateRef.current;
      const dt = st.last ? t - st.last : 0;
      st.last = t;
      if (playing) {
        st.acc += dt * speed;
        let i = st.idx;
        let guard = 0;
        while (st.acc >= frameDur(anim, i) && guard++ < 1000) {
          st.acc -= frameDur(anim, i);
          if (anim.pingpong && anim.frames.length > 1) {
            if (st.dir === 1 && i >= anim.frames.length - 1) { if (anim.loop) st.dir = -1; else { st.acc = 0; break; } }
            else if (st.dir === -1 && i <= 0) { if (anim.loop) st.dir = 1; else { st.acc = 0; break; } }
            i += st.dir;
          } else {
            if (i >= anim.frames.length - 1) { if (anim.loop) i = 0; else { st.acc = 0; break; } }
            else i++;
          }
        }
        if (i !== st.idx) { st.idx = i; setIdx(i); }
      }
      // draw
      const dpr = window.devicePixelRatio || 1;
      const box = c.parentElement.getBoundingClientRect();
      const W = Math.max(40, box.width - 8), H = 150;
      if (c.width !== Math.round(W * dpr) || c.height !== Math.round(H * dpr)) { c.width = Math.round(W * dpr); c.height = Math.round(H * dpr); patternRef.current = null; }
      const g = c.getContext("2d");
      g.setTransform(dpr, 0, 0, dpr, 0, 0);
      g.imageSmoothingEnabled = false;
      if (!patternRef.current) patternRef.current = makeChecker(g, 6, "#202126", "#292b31");
      if (bg === "checker") { g.fillStyle = patternRef.current; }
      else if (bg === "black") g.fillStyle = "#000";
      else if (bg === "white") g.fillStyle = "#fff";
      else g.fillStyle = "#22c55e";
      g.fillRect(0, 0, W, H);
      const safeIdx = Math.min(st.idx, anim.frames.length - 1);
      getBmp(anim.frames[safeIdx].assetId).then(bmp => {
        let z;
        if (zoomMode === "fit") z = Math.min((W - 8) / bmp.width, (H - 8) / bmp.height);
        else z = parseInt(zoomMode);
        const dw = bmp.width * z, dh = bmp.height * z;
        const frame = anim.frames[safeIdx];
        g.imageSmoothingEnabled = false;
        g.drawImage(bmp, Math.round((W - dw) / 2 + (frame.ox || 0) * z), Math.round((H - dh) / 2 + (frame.oy || 0) * z), dw, dh);
      }).catch(() => { });
    };
    raf = requestAnimationFrame(loop);
    return () => cancelAnimationFrame(raf);
  }, [anim, playing, speed, zoomMode, bg]);

  if (!anim) return <div className="text-zinc-500 text-xs">No animation.</div>;

  return (
    <div className="space-y-2">
      <div className="rounded border border-[#3c3e45] bg-[#141518] p-1">
        <canvas ref={canvasRef} style={{ width: "100%", height: 150 }} className="block" />
      </div>
      <div className="flex items-center gap-1">
        {playing
          ? <IconBtn icon={IC.pause} title="Pause" onClick={() => setPlaying(false)} />
          : <IconBtn icon={IC.play} title="Play" onClick={() => setPlaying(true)} />}
        <IconBtn icon={IC.stop} title="Stop" onClick={() => { stateRef.current.idx = 0; stateRef.current.acc = 0; stateRef.current.dir = 1; setIdx(0); setPlaying(false); }} />
        <span className="text-[11px] text-zinc-400 ml-1">{idx + 1} / {anim.frames.length}</span>
        <span className="text-[11px] text-sky-300 ml-auto truncate max-w-[110px]" title={anim.name}>{anim.name}</span>
      </div>
      <div className="flex items-center gap-2 text-[11px] text-zinc-400">
        <span>Speed</span>
        <input type="range" min="0.1" max="3" step="0.05" value={speed} onChange={e => setSpeed(parseFloat(e.target.value))} className="flex-1 accent-sky-500" />
        <span className="w-9 text-right">{speed.toFixed(2)}x</span>
      </div>
      <div className="flex gap-1">
        <select className={INPUT_CLS} value={zoomMode} onChange={e => setZoomMode(e.target.value)} title="Preview zoom">
          <option value="fit">Fit</option>
          <option value="1">1x (original)</option>
          <option value="2">2x</option>
          <option value="4">4x</option>
          <option value="8">8x</option>
        </select>
        <select className={INPUT_CLS} value={bg} onChange={e => setBg(e.target.value)} title="Preview background">
          <option value="checker">Checkerboard</option>
          <option value="black">Black</option>
          <option value="white">White</option>
          <option value="green">Green</option>
        </select>
      </div>
    </div>
  );
}

// ---------------- Right panel ----------------

function RightPanel(props) {
  const { project, anim, activeAnimId, frameIdx, tlSel, selAssets, mutate, setPrompt, settings, setSettings, toast } = props;

  const firstSelAsset = useMemo(() => {
    if (!selAssets.size) return null;
    const id = [...selAssets][0];
    return project.assets.find(a => a.id === id) || null;
  }, [selAssets, project.assets]);

  const selFrames = anim ? anim.frames.filter(f => tlSel.has(f.id)) : [];
  const curFrame = anim && anim.frames.length ? anim.frames[clamp(frameIdx, 0, anim.frames.length - 1)] : null;

  const setSelDuration = (v) => {
    mutate(p => {
      const a = p.animations.find(x => x.id === activeAnimId);
      for (const f of a.frames) if (tlSel.has(f.id)) f.duration = Math.max(0, Math.round(v));
    });
  };
  const setSelOffset = (dx, dy) => {
    mutate(p => {
      const a = p.animations.find(x => x.id === activeAnimId);
      for (const f of a.frames) if (tlSel.has(f.id)) { f.ox += dx; f.oy += dy; }
    });
  };
  const resetOffsets = () => {
    mutate(p => {
      const a = p.animations.find(x => x.id === activeAnimId);
      for (const f of a.frames) if (tlSel.has(f.id)) { f.ox = 0; f.oy = 0; }
    });
  };

  return (
    <div className="w-[268px] shrink-0 border-l border-[#2c2d31] bg-[#1b1c20] overflow-y-auto min-h-0">
      <Section title="Animation Preview">
        <PreviewPanel anim={anim} />
      </Section>

      <Section title="Sprite Properties">
        {firstSelAsset ? (
          <div className="space-y-1.5">
            <div className="text-xs text-zinc-200 truncate" title={firstSelAsset.name}>{firstSelAsset.name}</div>
            <div className="text-[11px] text-zinc-500">Size: {firstSelAsset.w} × {firstSelAsset.h} px</div>
            <div className="text-[11px] text-zinc-500">Group: {firstSelAsset.group || groupOf(firstSelAsset.name)}</div>
            <button className={BTN} onClick={() => props.onRenameAsset(firstSelAsset)}>Rename asset</button>
          </div>
        ) : (
          <div className="text-[11px] text-zinc-500">Select a sprite in the library to inspect it.</div>
        )}
      </Section>

      <Section title="Frame Settings">
        {curFrame && anim ? (
          <div className="space-y-2">
            <div className="text-[11px] text-zinc-500">
              {tlSel.size ? `${tlSel.size} frame(s) selected` : `Frame ${frameIdx + 1} (click a frame to select)`}
            </div>
            <label className="flex items-center gap-2 text-[11px] text-zinc-400">
              Duration ms
              <input type="number" min={0} step={10}
                value={curFrame.duration || 0}
                onChange={e => { const v = parseInt(e.target.value); if (!isNaN(v)) setSelDuration(v); }}
                className="w-20 bg-[#18191c] border border-[#3c3e45] rounded px-1.5 py-1 text-xs" />
              <span title="0 = use animation FPS">0 = auto</span>
            </label>
            <div className="flex items-center gap-1 text-[11px] text-zinc-400">
              <span>Offset</span>
              <div className="flex flex-col items-center gap-0.5">
                <button className={BTN + " px-1.5 py-0.5"} onClick={() => setSelOffset(0, -1)} title="Nudge up">↑</button>
                <div className="flex gap-0.5">
                  <button className={BTN + " px-1.5 py-0.5"} onClick={() => setSelOffset(-1, 0)} title="Nudge left">←</button>
                  <button className={BTN + " px-1.5 py-0.5"} onClick={() => setSelOffset(0, 1)} title="Nudge down">↓</button>
                  <button className={BTN + " px-1.5 py-0.5"} onClick={() => setSelOffset(1, 0)} title="Nudge right">→</button>
                </div>
              </div>
              <span className="text-zinc-600">x {curFrame.ox || 0}, y {curFrame.oy || 0}</span>
            </div>
            <div className="flex gap-1">
              <button className={BTN} onClick={resetOffsets}>Reset offset</button>
              <button className={BTN} onClick={() => { setSelDuration(0); toast("Duration set to auto (FPS) for selection"); }}>Auto duration</button>
            </div>
          </div>
        ) : (
          <div className="text-[11px] text-zinc-500">No frames in this animation yet.</div>
        )}
      </Section>

      <Section title="Animation Settings">
        {anim ? (
          <div className="space-y-2">
            <div className="flex items-center gap-2 text-[11px] text-zinc-400">
              <span className="w-10">Name</span>
              <input className={INPUT_CLS} value={anim.name}
                onChange={e => mutate(p => { p.animations.find(x => x.id === activeAnimId).name = e.target.value; }, { light: true })} />
            </div>
            <div className="flex items-center gap-2 text-[11px] text-zinc-400">
              <span className="w-10">FPS</span>
              <input type="number" min={1} max={120} className={INPUT_CLS} value={anim.fps}
                onChange={e => { const v = parseInt(e.target.value); if (v > 0) mutate(p => { p.animations.find(x => x.id === activeAnimId).fps = v; }); }} />
            </div>
            <Toggle checked={anim.loop} onChange={v => mutate(p => { p.animations.find(x => x.id === activeAnimId).loop = v; })} label="Loop" />
            <Toggle checked={!!anim.pingpong} onChange={v => mutate(p => { p.animations.find(x => x.id === activeAnimId).pingpong = v; })} label="Ping-pong playback" />
            <div className="flex gap-1 pt-1">
              <button className={BTN} onClick={props.onNewAnim}>New</button>
              <button className={BTN} onClick={props.onDuplicateAnim}>Duplicate</button>
              <button className={`${BTN} text-red-300 hover:bg-red-900/40`} onClick={props.onDeleteAnim}>Delete</button>
            </div>
          </div>
        ) : <div className="text-[11px] text-zinc-500">No animation.</div>}
      </Section>

      <Section title="Canvas Settings">
        <div className="space-y-2">
          <Toggle checked={settings.checker} onChange={v => setSettings(s => ({ ...s, checker: v }))} label="Checkerboard background" />
          <Toggle checked={settings.grid} onChange={v => setSettings(s => ({ ...s, grid: v }))} label="Show grid" />
          <div className="flex items-center gap-2 text-[11px] text-zinc-400">
            <span className="w-16">Grid size</span>
            <select className={INPUT_CLS} value={settings.gridSize} onChange={e => setSettings(s => ({ ...s, gridSize: parseInt(e.target.value) }))}>
              {[4, 8, 16, 32, 64].map(v => <option key={v} value={v}>{v} px</option>)}
            </select>
          </div>
          <div className="flex items-center gap-2 text-[11px] text-zinc-400">
            <span className="w-16">Background</span>
            <input type="color" value={settings.bg} onChange={e => setSettings(s => ({ ...s, bg: e.target.value }))}
              className="w-10 h-6 bg-transparent border border-[#3c3e45] rounded cursor-pointer" />
            <span className="text-zinc-600">{settings.bg}</span>
          </div>
          <Toggle checked={settings.onion} onChange={v => setSettings(s => ({ ...s, onion: v }))} label="Onion skinning" />
          {settings.onion && (
            <>
              <div className="flex items-center gap-2 text-[11px] text-zinc-400">
                <span className="w-16">Frames</span>
                <select className={INPUT_CLS} value={settings.onionFrames} onChange={e => setSettings(s => ({ ...s, onionFrames: parseInt(e.target.value) }))}>
                  {[1, 2, 3].map(v => <option key={v} value={v}>{v}</option>)}
                </select>
              </div>
              <div className="flex items-center gap-2 text-[11px] text-zinc-400">
                <span className="w-16">Opacity</span>
                <input type="range" min="0.05" max="0.8" step="0.05" value={settings.onionOpacity}
                  onChange={e => setSettings(s => ({ ...s, onionOpacity: parseFloat(e.target.value) }))} className="flex-1 accent-sky-500" />
              </div>
              <div className="flex gap-3">
                <Toggle checked={settings.onionPrev} onChange={v => setSettings(s => ({ ...s, onionPrev: v }))} label="Prev (red)" />
                <Toggle checked={settings.onionNext} onChange={v => setSettings(s => ({ ...s, onionNext: v }))} label="Next (cyan)" />
              </div>
            </>
          )}
        </div>
      </Section>
    </div>
  );
}

// ---------------- Sprite Sheet Importer ----------------

function SheetImporter({ assets, initialAssetId, onClose, onImport, toast }) {
  const [srcId, setSrcId] = useState(initialAssetId || (assets[0] && assets[0].id) || "");
  const [mode, setMode] = useState("size"); // size | grid
  const [fw, setFw] = useState(32);
  const [fh, setFh] = useState(32);
  const [cols, setCols] = useState(4);
  const [rows, setRows] = useState(2);
  const [margin, setMargin] = useState(0);
  const [spacing, setSpacing] = useState(0);
  const [sel, setSel] = useState(new Set());
  const [appendToAnim, setAppendToAnim] = useState(true);
  const canvasRef = useRef(null);
  const [bmp, setBmp] = useState(null);
  const [busy, setBusy] = useState(false);

  useEffect(() => {
    let alive = true;
    if (!srcId) { setBmp(null); return; }
    getBmp(srcId).then(b => { if (alive) setBmp(b); }).catch(() => setBmp(null));
    return () => { alive = false; };
  }, [srcId]);

  const cfg = useMemo(() => {
    if (!bmp) return null;
    const iw = bmp.width, ih = bmp.height;
    if (mode === "size") {
      const effFw = Math.max(1, fw), effFh = Math.max(1, fh);
      const c = Math.max(1, Math.floor((iw - 2 * margin + spacing) / (effFw + spacing)));
      const r = Math.max(1, Math.floor((ih - 2 * margin + spacing) / (effFh + spacing)));
      return { fw: effFw, fh: effFh, cols: c, rows: r, margin, spacing };
    } else {
      const c = Math.max(1, cols), r = Math.max(1, rows);
      const effFw = Math.max(1, Math.floor((iw - 2 * margin - (c - 1) * spacing) / c));
      const effFh = Math.max(1, Math.floor((ih - 2 * margin - (r - 1) * spacing) / r));
      return { fw: effFw, fh: effFh, cols: c, rows: r, margin, spacing };
    }
  }, [bmp, mode, fw, fh, cols, rows, margin, spacing]);

  // Live preview
  useEffect(() => {
    const c = canvasRef.current;
    if (!c || !bmp || !cfg) return;
    const maxW = 560, maxH = 300;
    const s = Math.min(maxW / bmp.width, maxH / bmp.height, 4);
    c.width = Math.round(bmp.width * s); c.height = Math.round(bmp.height * s);
    const g = c.getContext("2d");
    g.imageSmoothingEnabled = false;
    g.clearRect(0, 0, c.width, c.height);
    g.drawImage(bmp, 0, 0, c.width, c.height);
    g.strokeStyle = "rgba(56,189,248,0.9)";
    g.lineWidth = 1;
    const { fw: W, fh: H, cols: C, rows: R, margin: M, spacing: S } = cfg;
    for (let r = 0; r < R; r++) for (let cc = 0; cc < C; cc++) {
      const x = Math.round((M + cc * (W + S)) * s), y = Math.round((M + r * (H + S)) * s);
      const w = Math.round(W * s), h = Math.round(H * s);
      if (sel.has(r + ":" + cc)) {
        g.fillStyle = "rgba(56,189,248,0.3)";
        g.fillRect(x, y, w, h);
      }
      g.strokeRect(x + 0.5, y + 0.5, w - 1, h - 1);
    }
  }, [bmp, cfg, sel]);

  const clickCell = (e) => {
    if (!bmp || !cfg) return;
    const r = e.currentTarget.getBoundingClientRect();
    const x = (e.clientX - r.left) / r.width * bmp.width;
    const y = (e.clientY - r.top) / r.height * bmp.height;
    const { fw: W, fh: H, cols: C, rows: R, margin: M, spacing: S } = cfg;
    const relX = x - M, relY = y - M;
    if (relX < 0 || relY < 0) return;
    const cc = Math.floor(relX / (W + S));
    const rr = Math.floor(relY / (H + S));
    if (cc < 0 || rr < 0 || cc >= C || rr >= R) return;
    if (relX - cc * (W + S) > W || relY - rr * (H + S) > H) return;
    const key = rr + ":" + cc;
    const next = new Set(sel);
    if (next.has(key)) next.delete(key); else next.add(key);
    setSel(next);
  };

  const autoDetect = async () => {
    if (!bmp) return;
    const c = document.createElement("canvas");
    c.width = bmp.width; c.height = bmp.height;
    const g = c.getContext("2d");
    g.drawImage(bmp, 0, 0);
    let data;
    try { data = g.getImageData(0, 0, c.width, c.height).data; } catch (err) { toast("Cannot read image data", "error"); return; }
    const w = c.width, h = c.height;
    const colHas = new Array(w).fill(false);
    const rowHas = new Array(h).fill(false);
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        if (data[(y * w + x) * 4 + 3] > 8) { colHas[x] = true; rowHas[y] = true; }
      }
    }
    const runs = (arr) => {
      const out = [];
      let start = -1;
      for (let i = 0; i < arr.length; i++) {
        if (arr[i] && start < 0) start = i;
        if ((!arr[i] || i === arr.length - 1) && start >= 0) {
          const end = arr[i] ? i + 1 : i;
          out.push([start, end]);
          start = -1;
        }
      }
      return out;
    };
    const colRuns = runs(colHas), rowRuns = runs(rowHas);
    if (!colRuns.length || !rowRuns.length) { toast("Could not detect content. Use manual settings.", "warn"); return; }
    const widths = colRuns.map(r => r[1] - r[0]);
    const heights = rowRuns.map(r => r[1] - r[0]);
    const median = (a) => { const s = [...a].sort((x, y) => x - y); return s[Math.floor(s.length / 2)]; };
    const detFw = median(widths), detFh = median(heights);
    const detSpacing = colRuns.length > 1 ? Math.max(0, colRuns[1][0] - colRuns[0][1]) : 0;
    const detMargin = colRuns[0][0];
    setMode("size");
    setFw(detFw); setFh(detFh);
    setSpacing(detSpacing); setMargin(detMargin);
    setCols(colRuns.length); setRows(rowRuns.length);
    toast(`Detected ${colRuns.length}×${rowRuns.length} cells of ${detFw}×${detFh}`);
  };

  const selectAll = () => {
    if (!cfg) return;
    const s = new Set();
    for (let r = 0; r < cfg.rows; r++) for (let cc = 0; cc < cfg.cols; cc++) s.add(r + ":" + cc);
    setSel(s);
  };

  const doImport = async () => {
    if (!bmp || !cfg || !sel.size) { toast("Select at least one cell", "warn"); return; }
    setBusy(true);
    try {
      const baseName = assets.find(a => a.id === srcId)?.name || "sheet";
      const base = stripExt(baseName);
      const keys = [...sel].map(k => { const [r, cc] = k.split(":").map(Number); return { r, c: cc }; })
        .sort((a, b) => a.r - b.r || a.c - b.c);
      const { fw: W, fh: H, margin: M, spacing: S } = cfg;
      const newAssets = [];
      for (const k of keys) {
        const c = document.createElement("canvas");
        c.width = W; c.height = H;
        const g = c.getContext("2d");
        g.imageSmoothingEnabled = false;
        g.drawImage(bmp, M + k.c * (W + S), M + k.r * (H + S), W, H, 0, 0, W, H);
        const blob = await canvasToBlob(c, "image/png");
        newAssets.push({ blob, name: `${base}_r${k.r}c${k.c}.png`, w: W, h: H });
      }
      onImport(newAssets, appendToAnim);
      onClose();
    } catch (e) {
      toast("Import failed: " + e.message, "error");
    } finally { setBusy(false); }
  };

  return (
    <Modal title="Sprite Sheet Importer" onClose={onClose} width="w-[640px]" footer={
      <>
        <span className="text-[11px] text-zinc-500 mr-auto">{sel.size} cell(s) selected{cfg ? ` | cell ${cfg.fw}×${cfg.fh} | grid ${cfg.cols}×${cfg.rows}` : ""}</span>
        <button className={BTN} onClick={onClose}>Cancel</button>
        <button className={BTN_PRIMARY} onClick={doImport} disabled={busy || !sel.size}>{busy ? "Importing..." : "Import selected"}</button>
      </>
    }>
      <div className="space-y-3">
        <div className="flex gap-2 items-end">
          <div className="flex-1">
            <div className="text-[11px] text-zinc-400 mb-1">Source image</div>
            <select className={INPUT_CLS} value={srcId} onChange={e => { setSrcId(e.target.value); setSel(new Set()); }}>
              {assets.map(a => <option key={a.id} value={a.id}>{a.name} ({a.w}×{a.h})</option>)}
            </select>
          </div>
          <button className={BTN} onClick={autoDetect} disabled={!bmp}>Auto-detect grid</button>
        </div>

        <div className="grid grid-cols-3 gap-2">
          <div>
            <div className="text-[11px] text-zinc-400 mb-1">Slice by</div>
            <select className={INPUT_CLS} value={mode} onChange={e => setMode(e.target.value)}>
              <option value="size">Frame size (auto cols/rows)</option>
              <option value="grid">Columns/Rows (auto size)</option>
            </select>
          </div>
          {mode === "size" ? (
            <>
              <div>
                <div className="text-[11px] text-zinc-400 mb-1">Frame width</div>
                <NumInput value={fw} onChange={setFw} min={1} />
              </div>
              <div>
                <div className="text-[11px] text-zinc-400 mb-1">Frame height</div>
                <NumInput value={fh} onChange={setFh} min={1} />
              </div>
            </>
          ) : (
            <>
              <div>
                <div className="text-[11px] text-zinc-400 mb-1">Columns</div>
                <NumInput value={cols} onChange={setCols} min={1} />
              </div>
              <div>
                <div className="text-[11px] text-zinc-400 mb-1">Rows</div>
                <NumInput value={rows} onChange={setRows} min={1} />
              </div>
            </>
          )}
          <div>
            <div className="text-[11px] text-zinc-400 mb-1">Margin</div>
            <NumInput value={margin} onChange={setMargin} min={0} />
          </div>
          <div>
            <div className="text-[11px] text-zinc-400 mb-1">Spacing (h &amp; v)</div>
            <NumInput value={spacing} onChange={setSpacing} min={0} />
          </div>
          <div className="flex items-end">
            <Toggle checked={appendToAnim} onChange={setAppendToAnim} label="Append to timeline" />
          </div>
        </div>

        <div>
          <div className="flex items-center justify-between mb-1">
            <div className="text-[11px] text-zinc-400">Live slicing preview (click cells to select)</div>
            <button className={BTN_GHOST} onClick={selectAll}>Select all</button>
          </div>
          <div className="rounded border border-[#3c3e45] bg-[#141518] p-2 flex justify-center overflow-auto">
            <canvas ref={canvasRef} onClick={clickCell} className="cursor-crosshair" style={{ imageRendering: "pixelated" }} />
          </div>
        </div>
      </div>
    </Modal>
  );
}

// ---------------- Export dialog ----------------

async function composeAnimFrames(anim, frames, bg) {
  let maxW = 1, maxH = 1, minOx = 0, minOy = 0;
  const bmps = [];
  for (const f of frames) {
    const bmp = await getBmp(f.assetId);
    bmps.push(bmp);
    maxW = Math.max(maxW, bmp.width + Math.max(0, f.ox || 0));
    maxH = Math.max(maxH, bmp.height + Math.max(0, f.oy || 0));
    minOx = Math.min(minOx, f.ox || 0);
    minOy = Math.min(minOy, f.oy || 0);
  }
  const W = maxW - minOx, H = maxH - minOy;
  const out = [];
  for (let i = 0; i < frames.length; i++) {
    const f = frames[i];
    const c = document.createElement("canvas");
    c.width = W; c.height = H;
    const g = c.getContext("2d");
    g.imageSmoothingEnabled = false;
    if (bg) { g.fillStyle = bg; g.fillRect(0, 0, W, H); }
    g.drawImage(bmps[i], (f.ox || 0) - minOx, (f.oy || 0) - minOy);
    const id = g.getImageData(0, 0, W, H);
    out.push({ rgba: id.data, w: W, h: H, delayMs: frameDur(anim, i) });
  }
  return out;
}

async function scaleRGBA(frame, scale) {
  if (scale === 1) return frame;
  const src = document.createElement("canvas");
  src.width = frame.w; src.height = frame.h;
  src.getContext("2d").putImageData(new ImageData(frame.rgba, frame.w, frame.h), 0, 0);
  const dst = document.createElement("canvas");
  dst.width = frame.w * scale; dst.height = frame.h * scale;
  const g = dst.getContext("2d");
  g.imageSmoothingEnabled = false;
  g.drawImage(src, 0, 0, dst.width, dst.height);
  const id = g.getImageData(0, 0, dst.width, dst.height);
  return { rgba: id.data, w: dst.width, h: dst.height, delayMs: frame.delayMs };
}

function Exporter({ project, anim, tlSelIds, frameIdx, onClose, toast }) {
  const [scope, setScope] = useState("anim"); // anim | selected
  const [format, setFormat] = useState("gif"); // png | zip | gif | apng | webp | sheet
  const [layout, setLayout] = useState("grid"); // horizontal | vertical | grid
  const [cols, setCols] = useState(8);
  const [padding, setPadding] = useState(0);
  const [spacing, setSpacing] = useState(0);
  const [transparent, setTransparent] = useState(true);
  const [bgColor, setBgColor] = useState("#000000");
  const [scale, setScale] = useState(1);
  const [fpsOverride, setFpsOverride] = useState(anim ? anim.fps : 12);
  const [loop, setLoop] = useState(anim ? anim.loop : true);
  const [jsonMeta, setJsonMeta] = useState(true);
  const [godotTres, setGodotTres] = useState(false);
  const [reverseOrder, setReverseOrder] = useState(false);
  const [progress, setProgress] = useState("");

  const frames = useMemo(() => {
    if (!anim) return [];
    if (scope === "selected" && tlSelIds && tlSelIds.length) {
      return anim.frames.filter(f => tlSelIds.includes(f.id));
    }
    return anim.frames;
  }, [anim, scope, tlSelIds]);

  if (!anim) return null;

  const runExport = async () => {
    if (!frames.length) { toast("No frames to export", "warn"); return; }
    setProgress("Composing frames...");
    try {
      const effFps = fpsOverride > 0 ? fpsOverride : anim.fps;
      const order = reverseOrder ? [...frames].reverse() : frames;
      const animView = { fps: effFps, frames: order };

      if (format === "png") {
        const pickIdx = clamp(frameIdx, 0, order.length - 1);
        const composed = await composeAnimFrames(animView, [order[pickIdx]], null);
        const scaled = await scaleRGBA(composed[0], scale);
        const blob = await encodePNG(scaled.rgba, scaled.w, scaled.h);
        saveBlob(blob, `${sanitizeName(anim.name)}_frame${pickIdx + 1}.png`);
        toast("PNG frame exported");
      } else if (format === "zip") {
        setProgress("Encoding frames...");
        const composed = await composeAnimFrames(animView, order, null);
        const files = [];
        for (let i = 0; i < composed.length; i++) {
          const scaled = await scaleRGBA(composed[i], scale);
          const blob = await encodePNG(scaled.rgba, scaled.w, scaled.h);
          files.push({ name: `${sanitizeName(anim.name)}_${String(i + 1).padStart(4, "0")}.png`, data: new Uint8Array(await blob.arrayBuffer()) });
          setProgress(`Encoding frames... ${i + 1}/${composed.length}`);
        }
        saveBlob(makeZip(files), `${sanitizeName(project.name)}_${sanitizeName(anim.name)}_frames.zip`);
        toast(`${files.length} PNG frames exported as ZIP`);
      } else if (format === "gif" || format === "apng") {
        setProgress(`Encoding ${format.toUpperCase()}...`);
        let composed = await composeAnimFrames(animView, order, transparent ? null : bgColor);
        if (scale > 1) {
          const scaled = [];
          for (const f of composed) scaled.push(await scaleRGBA(f, scale));
          composed = scaled;
        }
        const blob = format === "gif"
          ? await encodeGIF(composed, loop)
          : await encodeAPNG(composed, loop);
        saveBlob(blob, `${sanitizeName(project.name)}_${sanitizeName(anim.name)}.${format}`);
        toast(`${format.toUpperCase()} exported (${composed.length} frames)`);
      } else if (format === "webp") {
        toast("Animated WebP encoding is not available in browsers. Use GIF or APNG instead.", "warn");
        return;
      } else if (format === "sheet") {
        setProgress("Building sprite sheet...");
        const composed = await composeAnimFrames(animView, order, null);
        const cellW = composed[0].w, cellH = composed[0].h;
        const count = composed.length;
        let C, R;
        if (layout === "horizontal") { C = count; R = 1; }
        else if (layout === "vertical") { C = 1; R = count; }
        else { C = Math.max(1, cols); R = Math.ceil(count / C); }
        const sheetW = (padding * 2) + C * cellW + (C - 1) * spacing;
        const sheetH = (padding * 2) + R * cellH + (R - 1) * spacing;
        const sheet = document.createElement("canvas");
        sheet.width = sheetW * scale; sheet.height = sheetH * scale;
        const g = sheet.getContext("2d");
        g.imageSmoothingEnabled = false;
        if (!transparent) { g.fillStyle = bgColor; g.fillRect(0, 0, sheet.width, sheet.height); }
        const positions = [];
        for (let i = 0; i < count; i++) {
          const cx = padding + (i % C) * (cellW + spacing);
          const cy = padding + Math.floor(i / C) * (cellH + spacing);
          positions.push({ x: cx * scale, y: cy * scale });
          const src = document.createElement("canvas");
          src.width = cellW; src.height = cellH;
          src.getContext("2d").putImageData(new ImageData(composed[i].rgba, cellW, cellH), 0, 0);
          g.drawImage(src, cx * scale, cy * scale, cellW * scale, cellH * scale);
        }
        const sheetBlob = await new Promise(res => sheet.toBlob(res, "image/png"));
        const baseName = `${sanitizeName(project.name)}_${sanitizeName(anim.name)}`;
        if (jsonMeta || godotTres) {
          const files = [{ name: `${baseName}.png`, data: new Uint8Array(await sheetBlob.arrayBuffer()) }];
          if (jsonMeta) {
            const meta = {
              app: "pixel-studio", animation: anim.name, fps: effFps, loop,
              frameWidth: cellW * scale, frameHeight: cellH * scale,
              columns: C, rows: R, count,
              spacing: spacing * scale, padding: padding * scale, scale,
              frames: positions.map((p, i) => ({
                index: i, x: p.x, y: p.y, w: cellW * scale, h: cellH * scale,
                duration: frameDur(animView, i)
              }))
            };
            files.push({ name: `${baseName}.json`, data: new TextEncoder().encode(JSON.stringify(meta, null, 2)) });
          }
          if (godotTres) {
            let tres = `[gd_resource type="SpriteFrames" load_steps=${count + 2} format=3]\n\n`;
            tres += `[ext_resource type="Texture2D" path="res://${baseName}.png" id="1_sheet"]\n\n`;
            const subIds = [];
            for (let i = 0; i < count; i++) {
              const id = `Atlas_${i}`;
              subIds.push(id);
              tres += `[sub_resource type="AtlasTexture" id="${id}"]\natlas = ExtResource("1_sheet")\nregion = Rect2(${positions[i].x}, ${positions[i].y}, ${cellW * scale}, ${cellH * scale})\n\n`;
            }
            tres += `[resource]\nanimations = [{\n"frames": [`;
            tres += subIds.map(id => `{\n"duration": 1.0,\n"texture": SubResource("${id}")\n}`).join(", ");
            tres += `],\n"loop": ${loop ? "true" : "false"},\n"name": &"${sanitizeName(anim.name)}",\n"speed": ${effFps}\n}]\n`;
            files.push({ name: `${baseName}.tres`, data: new TextEncoder().encode(tres) });
          }
          saveBlob(makeZip(files), `${baseName}_spritesheet.zip`);
        } else {
          saveBlob(sheetBlob, `${baseName}_sheet.png`);
        }
        toast(`Sprite sheet exported: ${C}×${R} grid, ${count} frames`);
      }
      onClose();
    } catch (e) {
      toast("Export failed: " + (e.message || e), "error");
    } finally { setProgress(""); }
  };

  const formats = [
    { id: "png", label: "PNG (current frame)" },
    { id: "zip", label: "ZIP of individual PNG frames" },
    { id: "gif", label: "Animated GIF" },
    { id: "apng", label: "Animated PNG (APNG)" },
    { id: "webp", label: "Animated WebP (unavailable in browsers)" },
    { id: "sheet", label: "Sprite sheet (PNG + metadata)" },
  ];

  return (
    <Modal title={`Export: ${anim.name}`} onClose={onClose} width="w-[560px]" footer={
      <>
        {progress && <span className="text-[11px] text-sky-300 mr-auto">{progress}</span>}
        <button className={BTN} onClick={onClose}>Cancel</button>
        <button className={BTN_PRIMARY} onClick={runExport} disabled={!!progress || !frames.length}>
          <span className="inline-flex items-center gap-1"><Icon path={IC.download} size={12} /> Export</span>
        </button>
      </>
    }>
      <div className="space-y-3">
        {!frames.length && <div className="text-xs text-amber-300">This animation has no frames to export.</div>}
        <div className="grid grid-cols-2 gap-2">
          <div>
            <div className="text-[11px] text-zinc-400 mb-1">Scope</div>
            <select className={INPUT_CLS} value={scope} onChange={e => setScope(e.target.value)}>
              <option value="anim">Whole animation ({anim.frames.length} frames)</option>
              {anim.frames.length !== frames.length && <option value="selected">Selected frames only ({frames.length})</option>}
            </select>
          </div>
          <div>
            <div className="text-[11px] text-zinc-400 mb-1">Format</div>
            <select className={INPUT_CLS} value={format} onChange={e => setFormat(e.target.value)}>
              {formats.map(f => <option key={f.id} value={f.id} disabled={f.id === "webp"}>{f.label}</option>)}
            </select>
          </div>
        </div>

        {(format === "gif" || format === "apng" || format === "sheet") && (
          <div className="grid grid-cols-3 gap-2">
            <div>
              <div className="text-[11px] text-zinc-400 mb-1">FPS</div>
              <NumInput value={fpsOverride} onChange={setFpsOverride} min={1} max={120} />
            </div>
            <div>
              <div className="text-[11px] text-zinc-400 mb-1">Scale</div>
              <select className={INPUT_CLS} value={scale} onChange={e => setScale(parseInt(e.target.value))}>
                {[1, 2, 3, 4].map(v => <option key={v} value={v}>{v}x (nearest)</option>)}
              </select>
            </div>
            <div className="flex items-end pb-1">
              <Toggle checked={loop} onChange={setLoop} label="Loop" />
            </div>
          </div>
        )}

        {format === "sheet" && (
          <div className="space-y-2 rounded border border-[#3c3e45] p-2">
            <div className="grid grid-cols-3 gap-2">
              <div>
                <div className="text-[11px] text-zinc-400 mb-1">Layout</div>
                <select className={INPUT_CLS} value={layout} onChange={e => setLayout(e.target.value)}>
                  <option value="grid">Grid</option>
                  <option value="horizontal">Horizontal strip</option>
                  <option value="vertical">Vertical strip</option>
                </select>
              </div>
              <div>
                <div className="text-[11px] text-zinc-400 mb-1">Columns (grid)</div>
                <NumInput value={cols} onChange={setCols} min={1} disabled={layout !== "grid"} />
              </div>
              <div>
                <div className="text-[11px] text-zinc-400 mb-1">Frame order</div>
                <select className={INPUT_CLS} value={reverseOrder ? "rev" : "fwd"} onChange={e => setReverseOrder(e.target.value === "rev")}>
                  <option value="fwd">Normal</option>
                  <option value="rev">Reversed</option>
                </select>
              </div>
              <div>
                <div className="text-[11px] text-zinc-400 mb-1">Padding</div>
                <NumInput value={padding} onChange={setPadding} min={0} />
              </div>
              <div>
                <div className="text-[11px] text-zinc-400 mb-1">Spacing</div>
                <NumInput value={spacing} onChange={setSpacing} min={0} />
              </div>
              <div className="flex items-end pb-1">
                <Toggle checked={transparent} onChange={setTransparent} label="Transparent bg" />
              </div>
            </div>
            {!transparent && (
              <div className="flex items-center gap-2 text-[11px] text-zinc-400">
                <span>Background</span>
                <input type="color" value={bgColor} onChange={e => setBgColor(e.target.value)} className="w-10 h-6 bg-transparent border border-[#3c3e45] rounded cursor-pointer" />
              </div>
            )}
            <div className="flex flex-col gap-1.5 pt-1">
              <Toggle checked={jsonMeta} onChange={setJsonMeta} label="Generic JSON metadata" />
              <Toggle checked={godotTres} onChange={setGodotTres} label="Godot SpriteFrames (.tres, engine compatible)" />
            </div>
          </div>
        )}

        <div className="text-[11px] text-zinc-500 leading-relaxed">
          Frames are composed at original resolution with their offsets applied. Nothing is resized or
          re-compressed unless you choose a scale. Pixel art stays sharp: nearest-neighbor only.
        </div>
      </div>
    </Modal>
  );
}

// ---------------- Open Project dialog ----------------

function OpenProjectDialog({ onClose, onLoad, onDelete, currentId }) {
  const [projects, setProjects] = useState([]);
  useEffect(() => { idbAll("projects").then(list => { list.sort((a, b) => (b.updatedAt || 0) - (a.updatedAt || 0)); setProjects(list); }); }, []);
  return (
    <Modal title="Open Project" onClose={onClose} width="w-[440px]">
      {!projects.length && <div className="text-xs text-zinc-500">No saved projects found.</div>}
      <div className="space-y-1">
        {projects.map(p => (
          <div key={p.id} className={`flex items-center gap-2 px-3 py-2 rounded border ${p.id === currentId ? "border-sky-700 bg-sky-900/20" : "border-[#3c3e45] hover:bg-[#26272b]"}`}>
            <button className="flex-1 text-left" onClick={() => onLoad(p.id)}>
              <div className="text-xs text-zinc-100">{p.name}</div>
              <div className="text-[10px] text-zinc-500">
                {new Date(p.updatedAt).toLocaleString()} | {p.animations?.length || 0} animations, {p.assets?.length || 0} assets
              </div>
            </button>
            <button className={`${BTN_GHOST} text-red-300`} onClick={() => { if (confirm(`Delete project "${p.name}"? Asset data will be removed.`)) { onDelete(p.id); setProjects(list => list.filter(x => x.id !== p.id)); } }}>Delete</button>
          </div>
        ))}
      </div>
    </Modal>
  );
}

// ---------------- Settings dialog ----------------

function SettingsDialog({ project, settings, setSettings, onClose, toast }) {
  const [usage, setUsage] = useState(null);
  useEffect(() => {
    if (navigator.storage && navigator.storage.estimate) {
      navigator.storage.estimate().then(e => setUsage(e)).catch(() => { });
    }
  }, []);
  return (
    <Modal title="Settings" onClose={onClose} width="w-[420px]" footer={<button className={BTN_PRIMARY} onClick={onClose}>Done</button>}>
      <div className="space-y-3">
        <Toggle checked={settings.autosave} onChange={v => setSettings(s => ({ ...s, autosave: v }))} label="Autosave project to browser storage" />
        <div className="flex items-center gap-2 text-[11px] text-zinc-400">
          <span className="w-40">Default frame duration</span>
          <NumInput value={settings.defaultDuration} onChange={v => setSettings(s => ({ ...s, defaultDuration: Math.max(0, Math.round(v)) }))} min={0} step={10} />
          <span>ms</span>
        </div>
        <div className="flex items-center gap-2 text-[11px] text-zinc-400">
          <span className="w-40">Checkerboard tile</span>
          <select className={INPUT_CLS} value={settings.checkerSize} onChange={e => setSettings(s => ({ ...s, checkerSize: parseInt(e.target.value) }))}>
            {[4, 6, 8, 12, 16].map(v => <option key={v} value={v}>{v} px</option>)}
          </select>
        </div>
        <button className={BTN} onClick={async () => {
          const all = await idbAll("assets");
          const used = new Set(project.assets.map(a => a.id));
          const orphans = all.filter(r => !used.has(r.id));
          for (const o of orphans) await idbDel("assets", o.id);
          toast(orphans.length ? `Removed ${orphans.length} orphaned asset(s)` : "No orphaned asset data");
        }}>Clean orphaned asset data</button>
        {usage && (
          <div className="text-[11px] text-zinc-500">
            Browser storage used: {formatBytes(usage.usage)} of ~{formatBytes(usage.quota)}
          </div>
        )}
        <div className="text-[11px] text-zinc-500 leading-relaxed border-t border-[#33353b] pt-2">
          Everything is processed and stored locally in your browser. Uploaded sprites are never
          resized, cropped, recolored or re-compressed; exports are generated from the original pixels.
        </div>
      </div>
    </Modal>
  );
}

// ---------------- Main App ----------------

function newProject(name) {
  const now = Date.now();
  return {
    id: uid(),
    name: name || "Untitled Project",
    createdAt: now,
    updatedAt: now,
    assets: [],
    folders: [],
    animations: [{ id: uid(), name: "Idle", fps: 12, loop: true, pingpong: false, frames: [] }],
    assetCounter: 1,
  };
}

function defaultSettings() {
  return {
    grid: false, gridSize: 16, checker: true, bg: "#15161a",
    onion: false, onionFrames: 1, onionOpacity: 0.35, onionPrev: true, onionNext: true,
    defaultDuration: 100, autosave: true, checkerSize: 8,
  };
}

export default function App() {
  const [booted, setBooted] = useState(false);
  const [project, setProject] = useState(null);
  const [settings, setSettingsState] = useState(defaultSettings());
  const [view, setView] = useState({ zoom: 4, panX: 0, panY: 0 });
  const [activeAnimId, setActiveAnimId] = useState(null);
  const [frameIdx, setFrameIdx] = useState(0);
  const [playing, setPlaying] = useState(false);
  const [selAssets, setSelAssets] = useState(new Set());
  const [tlSel, setTlSel] = useState(new Set());
  const [sort, setSort] = useState("upload");
  const [search, setSearch] = useState("");
  const [grouped, setGrouped] = useState(false);
  const [activeFolder, setActiveFolder] = useState(null);
  const [toasts, setToasts] = useState([]);
  const [savedState, setSavedState] = useState("saved");
  const [prompt, setPrompt] = useState(null);
  const [showOpen, setShowOpen] = useState(false);
  const [showSettings, setShowSettings] = useState(false);
  const [showExport, setShowExport] = useState(false);
  const [sheetImport, setSheetImport] = useState(null); // {assetId}
  const [compare, setCompare] = useState(false);
  const [uploading, setUploading] = useState("");
  const [clipboardVer, setClipboardVer] = useState(0);
  const [dragOverApp, setDragOverApp] = useState(false);
  const clipboardRef = useRef([]);

  // history
  const undoRef = useRef([]);
  const redoRef = useRef([]);
  const [, forceHist] = useState(0);
  const pendingBlobs = useRef(new Set());
  const settingsRef = useRef(settings);
  settingsRef.current = settings;

  const toast = useCallback((msg, type = "info") => {
    const id = uid();
    setToasts(t => [...t.slice(-4), { id, msg, type }]);
    setTimeout(() => setToasts(t => t.filter(x => x.id !== id)), 3600);
  }, []);

  const anim = useMemo(() => project ? project.animations.find(a => a.id === activeAnimId) || project.animations[0] || null : null, [project, activeAnimId]);

  // Ensure activeAnimId valid
  useEffect(() => {
    if (project && !project.animations.find(a => a.id === activeAnimId)) {
      setActiveAnimId(project.animations[0] ? project.animations[0].id : null);
    }
  }, [project, activeAnimId]);

  // ---------- mutations & history ----------
  // projectRef always mirrors the current project synchronously; side-effect-free
  // state updates keep history correct even under StrictMode double invocation.
  const projectRef = useRef(null);
  projectRef.current = project;

  const applyProject = (next) => { projectRef.current = next; setProject(next); };

  const setSettings = (updater) => setSettingsState(s => (typeof updater === "function" ? updater(s) : updater));

  const mutate = useCallback((fn) => {
    const prev = projectRef.current;
    if (!prev) return;
    undoRef.current.push(prev);
    if (undoRef.current.length > 60) undoRef.current.shift();
    redoRef.current = [];
    const draft = structuredClone(prev);
    fn(draft);
    draft.updatedAt = Date.now();
    applyProject(draft);
    forceHist(v => v + 1);
  }, []);

  const undo = useCallback(() => {
    if (!undoRef.current.length || !projectRef.current) return;
    redoRef.current.push(projectRef.current);
    applyProject(undoRef.current.pop());
    forceHist(v => v + 1);
  }, []);

  const redo = useCallback(() => {
    if (!redoRef.current.length || !projectRef.current) return;
    undoRef.current.push(projectRef.current);
    applyProject(redoRef.current.pop());
    forceHist(v => v + 1);
  }, []);

  // ---------- persistence ----------
  const saveNow = useCallback(async () => {
    if (!project) return;
    try {
      setSavedState("saving");
      await idbPut("projects", JSON.parse(JSON.stringify(project)));
      for (const id of pendingBlobs.current) {
        const blob = blobStore.get(id);
        if (blob) await idbPut("assets", { id, blob });
      }
      pendingBlobs.current.clear();
      setSavedState("saved");
    } catch (e) {
      setSavedState("error");
      toast("Save failed: " + (e.message || e), "error");
    }
  }, [project, toast]);

  // Autosave (debounced)
  useEffect(() => {
    if (!project || !settingsRef.current.autosave) return;
    setSavedState("dirty");
    const t = setTimeout(() => { saveNow(); }, 1200);
    return () => clearTimeout(t);
  }, [project, saveNow]);

  // ---------- project lifecycle ----------
  const hydrate = useCallback((proj) => {
    clearRuntimeStores();
    pendingBlobs.current = new Set();
    undoRef.current = []; redoRef.current = [];
    applyProject(proj);
    setActiveAnimId(proj.animations[0] ? proj.animations[0].id : null);
    setFrameIdx(0); setTlSel(new Set()); setSelAssets(new Set());
    setPlaying(false);
    localStorage.setItem("pxstudio:last", proj.id);
    forceHist(v => v + 1);
  }, []);

  const createProject = useCallback((name, silent) => {
    const p = newProject(name);
    p.settings = defaultSettings();
    hydrate(p);
    if (!silent) toast(`Project "${p.name}" created`);
  }, [hydrate, toast]);

  const loadProjectById = useCallback(async (id) => {
    try {
      const proj = await idbGet("projects", id);
      if (!proj) { toast("Project not found", "error"); return; }
      if (proj.settings) setSettingsState(s => ({ ...s, ...proj.settings }));
      hydrate(proj);
      setShowOpen(false);
      toast(`Project "${proj.name}" loaded`);
    } catch (e) {
      toast("Failed to load project: " + (e.message || e), "error");
    }
  }, [hydrate, toast]);

  const deleteProjectById = useCallback(async (id) => {
    const proj = await idbGet("projects", id);
    if (proj) for (const a of proj.assets || []) await idbDel("assets", a.id).catch(() => { });
    await idbDel("projects", id);
    if (project && project.id === id) createProject("Untitled Project", true);
    toast("Project deleted");
  }, [project, createProject, toast]);

  // Boot
  useEffect(() => {
    (async () => {
      try {
        const lastId = localStorage.getItem("pxstudio:last");
        let proj = lastId ? await idbGet("projects", lastId) : null;
        if (!proj) {
          const all = await idbAll("projects");
          all.sort((a, b) => (b.updatedAt || 0) - (a.updatedAt || 0));
          proj = all[0] || null;
        }
        if (proj && proj.settings) setSettingsState(s => ({ ...s, ...proj.settings }));
        if (proj) { hydrate(proj); } else { createProject("Untitled Project", true); }
      } catch (e) {
        createProject("Untitled Project", true);
      }
      setBooted(true);
    })();
  }, [hydrate, createProject]);

  // persist settings into project on change (light, no history)
  useEffect(() => {
    if (!projectRef.current) return;
    const np = { ...projectRef.current, settings: { ...settings } };
    applyProject(np);
  }, [settings]); // eslint-disable-line

  // ---------- upload pipeline ----------
  const makeAssetFromBlob = async (blob, name) => {
    const bmp = await createImageBitmap(blob);
    const asset = {
      id: uid(), name, w: bmp.width, h: bmp.height,
      group: groupOf(name), folderId: activeFolder || null, order: 0,
    };
    blobStore.set(asset.id, blob);
    bmpCache.set(asset.id, bmp);
    pendingBlobs.current.add(asset.id);
    return asset;
  };

  const decodeGifFrames = async (blob, baseName) => {
    if (typeof ImageDecoder === "undefined") return null;
    try {
      const dec = new ImageDecoder({ data: blob, type: "image/gif" });
      await dec.tracks.ready;
      const track = dec.tracks.selectedTrack;
      const count = Math.min(track.frameCount || 1, 500);
      const out = [];
      for (let i = 0; i < count; i++) {
        const { image } = await dec.decode({ frameIndex: i });
        const frameBmp = await createImageBitmap(image);
        image.close();
        const c = document.createElement("canvas");
        c.width = frameBmp.width; c.height = frameBmp.height;
        c.getContext("2d").drawImage(frameBmp, 0, 0);
        frameBmp.close ? frameBmp.close() : null;
        const frameBlob = await canvasToBlob(c, "image/png");
        out.push(await makeAssetFromBlob(frameBlob, `${baseName}_f${String(i).padStart(3, "0")}.png`));
      }
      return out;
    } catch (e) {
      return null;
    }
  };

  const addFiles = async (fileList) => {
    const files = [...fileList];
    setUploading("Importing 0/" + files.length + "...");
    const added = [];
    let orderBase = project ? project.assetCounter : 1;
    try {
      for (let fi = 0; fi < files.length; fi++) {
        const file = files[fi];
        setUploading(`Importing ${fi + 1}/${files.length}: ${file.name}`);
        const lower = file.name.toLowerCase();
        try {
          if (lower.endsWith(".zip")) {
            const entries = await unzip(file);
            const imgEntries = entries.filter(e => /\.(png|jpe?g|webp|gif)$/i.test(e.name));
            for (const e of imgEntries) {
              const ext = e.name.toLowerCase().split(".").pop();
              const mime = ext === "png" ? "image/png" : ext === "webp" ? "image/webp" : ext === "gif" ? "image/gif" : "image/jpeg";
              const blob = new Blob([e.data], { type: mime });
              added.push(await makeAssetFromBlob(blob, e.name));
            }
          } else if (lower.endsWith(".gif")) {
            const base = stripExt(file.name);
            let frames = await decodeGifFrames(file, base);
            if (!frames || !frames.length) {
              // fall back to first frame as a still image
              added.push(await makeAssetFromBlob(file, file.name));
            } else {
              added.push(...frames);
            }
          } else if (/\.(png|jpe?g|webp)$/i.test(lower)) {
            added.push(await makeAssetFromBlob(file, file.name));
          } else {
            toast(`Skipped unsupported file: ${file.name}`, "warn");
          }
        } catch (e) {
          toast(`Failed to import ${file.name}: ${e.message || e}`, "error");
        }
      }
      if (added.length) {
        const withOrder = added.map((a, i) => ({ ...a, order: orderBase + i }));
        mutate(p => {
          p.assets.push(...withOrder);
          p.assetCounter = orderBase + withOrder.length;
        });
        toast(`Imported ${withOrder.length} sprite(s)`);
      } else {
        toast("No images found in the dropped content", "warn");
      }
    } finally {
      setUploading("");
    }
  };

  // ---------- asset actions ----------
  const deleteAssets = () => {
    if (!selAssets.size) return;
    const n = selAssets.size;
    mutate(p => { p.assets = p.assets.filter(a => !selAssets.has(a.id)); });
    for (const id of selAssets) { bmpCache.delete(id); blobStore.delete(id); }
    setSelAssets(new Set());
    toast(`Deleted ${n} asset(s) from library`);
  };

  const duplicateAssets = () => {
    if (!selAssets.size) return;
    const copies = [];
    let order = project.assetCounter;
    for (const a of project.assets) {
      if (!selAssets.has(a.id)) continue;
      const dot = a.name.lastIndexOf(".");
      const copy = {
        ...a, id: uid(),
        name: a.name.slice(0, dot) + "_copy" + a.name.slice(dot),
        order: order++,
      };
      // share the same blob (original pixels preserved)
      getBlob(a.id).then(b => { blobStore.set(copy.id, b); pendingBlobs.current.add(copy.id); }).catch(() => { });
      copies.push(copy);
    }
    mutate(p => { p.assets.push(...copies); p.assetCounter = order; });
    toast(`Duplicated ${copies.length} asset(s)`);
  };

  const reorderAssets = (movingIds, targetId, before) => {
    mutate(p => {
      const moving = p.assets.filter(a => movingIds.includes(a.id));
      const rest = p.assets.filter(a => !movingIds.includes(a.id));
      let idx = rest.findIndex(a => a.id === targetId);
      if (idx < 0) return;
      if (!before) idx++;
      rest.splice(idx, 0, ...moving);
      p.assets = rest.map((a, i) => ({ ...a, order: i + 1 }));
      p.assetCounter = p.assets.length + 1;
    });
  };

  const moveAssets = (ids, folderId) => {
    mutate(p => {
      for (const a of p.assets) if (ids.includes(a.id)) a.folderId = folderId === "__none" ? null : folderId;
    });
  };

  // ---------- animation actions ----------
  const newAnim = () => {
    setPrompt({
      title: "New Animation", label: "Animation name", initial: DEFAULT_ANIM_NAMES[project.animations.length % DEFAULT_ANIM_NAMES.length],
      onSubmit: (name) => {
        mutate(p => {
          const a = { id: uid(), name, fps: 12, loop: true, pingpong: false, frames: [] };
          p.animations.push(a);
        });
        setPrompt(null);
      },
    });
  };

  const renameAnim = (a) => {
    setPrompt({
      title: "Rename Animation", label: "Animation name", initial: a.name,
      onSubmit: (name) => { mutate(p => { p.animations.find(x => x.id === a.id).name = name; }); setPrompt(null); },
    });
  };

  const duplicateAnim = () => {
    if (!anim) return;
    mutate(p => {
      const src = p.animations.find(x => x.id === anim.id);
      const copy = structuredClone(src);
      copy.id = uid();
      copy.name = src.name + " copy";
      for (const f of copy.frames) f.id = uid();
      p.animations.push(copy);
    });
  };

  const deleteAnim = () => {
    if (!anim || project.animations.length <= 1) { toast("A project needs at least one animation", "warn"); return; }
    if (!confirm(`Delete animation "${anim.name}"?`)) return;
    mutate(p => { p.animations = p.animations.filter(x => x.id !== anim.id); });
  };

  // ---------- playback engine (main timeline) ----------
  const playRef = useRef({ acc: 0, dir: 1, last: 0 });
  const frameIdxRef = useRef(0);
  frameIdxRef.current = frameIdx;

  useEffect(() => {
    if (!playing || !anim || !anim.frames.length) return;
    let raf;
    const tick = (t) => {
      raf = requestAnimationFrame(tick);
      const st = playRef.current;
      const dt = st.last ? t - st.last : 16;
      st.last = t;
      st.acc += dt;
      const n = anim.frames.length;
      let i = frameIdxRef.current;
      let guard = 0;
      while (st.acc >= frameDur(anim, i) && guard++ < 1000) {
        st.acc -= frameDur(anim, i);
        if (anim.pingpong && n > 1) {
          if (st.dir === 1 && i >= n - 1) { if (anim.loop) st.dir = -1; else { setPlaying(false); setFrameIdx(n - 1); return; } }
          else if (st.dir === -1 && i <= 0) { if (anim.loop) st.dir = 1; else { setPlaying(false); setFrameIdx(0); return; } }
          i += st.dir;
        } else {
          if (i >= n - 1) { if (anim.loop) i = 0; else { setPlaying(false); setFrameIdx(n - 1); return; } }
          else i++;
        }
      }
      if (i !== frameIdxRef.current) { frameIdxRef.current = i; setFrameIdx(i); }
    };
    raf = requestAnimationFrame(tick);
    return () => { cancelAnimationFrame(raf); playRef.current.last = 0; };
  }, [playing, anim]);

  // ---------- keyboard shortcuts ----------
  useEffect(() => {
    const onKey = (e) => {
      const tag = (e.target.tagName || "").toLowerCase();
      if (tag === "input" || tag === "textarea" || tag === "select") return;
      if (prompt) return;
      const ctrl = e.ctrlKey || e.metaKey;
      if (ctrl && e.key.toLowerCase() === "z") { e.preventDefault(); undo(); return; }
      if (ctrl && (e.key.toLowerCase() === "y" || (e.shiftKey && e.key.toLowerCase() === "z"))) { e.preventDefault(); redo(); return; }
      if (ctrl && e.key.toLowerCase() === "s") { e.preventDefault(); saveNow(); toast("Project saved"); return; }
      if (ctrl && e.key.toLowerCase() === "c") { e.preventDefault(); const sel = anim ? anim.frames.filter(f => tlSel.has(f.id)) : []; clipboardRef.current = sel.map(f => ({ assetId: f.assetId, duration: f.duration, ox: f.ox, oy: f.oy })); setClipboardVer(v => v + 1); return; }
      if (ctrl && e.key.toLowerCase() === "v") {
        e.preventDefault();
        if (clipboardRef.current.length && anim) {
          mutate(p => {
            const a = p.animations.find(x => x.id === anim.id);
            a.frames.splice(frameIdx + 1, 0, ...clipboardRef.current.map(f => ({ ...f, id: uid() })));
          });
        }
        return;
      }
      if (ctrl && e.key.toLowerCase() === "d") { e.preventDefault(); if (tlSel.size && anim) { mutate(p => { const a = p.animations.find(x => x.id === anim.id); const copies = a.frames.filter(f => tlSel.has(f.id)).map(f => ({ ...f, id: uid() })); const lastIdx = a.frames.reduce((acc, f, i) => tlSel.has(f.id) ? i : acc, -1); a.frames.splice(lastIdx + 1, 0, ...copies); }); } return; }
      if (ctrl && e.key.toLowerCase() === "o") { e.preventDefault(); setCompare(c => !c); return; }
      switch (e.key) {
        case " ":
          e.preventDefault();
          if (anim && anim.frames.length) setPlaying(pl => !pl);
          break;
        case "ArrowLeft": setFrameIdx(i => clamp(i - 1, 0, Math.max(0, (anim ? anim.frames.length : 1) - 1))); break;
        case "ArrowRight": setFrameIdx(i => clamp(i + 1, 0, Math.max(0, (anim ? anim.frames.length : 1) - 1))); break;
        case "Home": setFrameIdx(0); break;
        case "End": if (anim) setFrameIdx(Math.max(0, anim.frames.length - 1)); break;
        case "Delete":
        case "Backspace":
          if (tlSel.size && anim) {
            mutate(p => { const a = p.animations.find(x => x.id === anim.id); a.frames = a.frames.filter(f => !tlSel.has(f.id)); });
            setTlSel(new Set());
          }
          break;
        case "g": case "G": setSettings(s => ({ ...s, grid: !s.grid })); break;
        case "o": case "O": setSettings(s => ({ ...s, onion: !s.onion })); break;
        case "f": case "F": {
          if (anim && anim.frames.length) {
            const fr = anim.frames[clamp(frameIdx, 0, anim.frames.length - 1)];
            getBmp(fr.assetId).then(bmp => {
              const el = document.querySelector("canvas");
              const z = clamp(Math.min((window.innerWidth * 0.5) / bmp.width, (window.innerHeight * 0.5) / bmp.height), 0.05, 32);
              setView({ zoom: z, panX: 0, panY: 0 });
            }).catch(() => { });
          }
          break;
        }
        case "+": case "=": setView(v => ({ ...v, zoom: clamp(v.zoom * 2, 0.05, 32) })); break;
        case "-": setView(v => ({ ...v, zoom: clamp(v.zoom / 2, 0.05, 32) })); break;
        default: break;
      }
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [anim, tlSel, frameIdx, prompt, undo, redo, saveNow, mutate, toast]);

  // ---------- project import/export ----------
  const exportProjectFile = async () => {
    try {
      toast("Packing project...");
      const assets = [];
      for (const a of project.assets) {
        const blob = await getBlob(a.id);
        assets.push({ id: a.id, name: a.name, type: blob.type || "image/png", data: await blobToDataURL(blob) });
      }
      const json = JSON.stringify({ app: "pixel-studio", version: 1, project: { ...project, settings: { ...settings } }, assets });
      saveBlob(new Blob([json], { type: "application/json" }), `${sanitizeName(project.name)}.pixelstudio.json`);
      toast("Project file exported");
    } catch (e) {
      toast("Export failed: " + (e.message || e), "error");
    }
  };

  const importProjectFile = async (file) => {
    try {
      toast("Reading project file...");
      const text = await file.text();
      const data = JSON.parse(text);
      if (data.app !== "pixel-studio" || !data.project) throw new Error("Not a Pixel Studio project file");
      for (const a of data.assets || []) {
        const blob = await (await fetch(a.data)).blob();
        blobStore.set(a.id, blob);
        pendingBlobs.current.add(a.id);
      }
      hydrate(data.project);
      if (data.project.settings) setSettingsState(s => ({ ...s, ...data.project.settings }));
      toast(`Project "${data.project.name}" imported with ${data.assets.length} asset(s)`);
    } catch (e) {
      toast("Import failed: " + (e.message || e), "error");
    }
  };

  // ---------- drag & drop on whole app ----------
  const appDragCount = useRef(0);

  if (!booted) {
    return <div className="h-screen w-screen bg-[#141518] text-zinc-400 flex items-center justify-center text-sm">Loading Pixel Studio...</div>;
  }
  if (!project) return null;

  const menus = [
    {
      label: "File", items: [
        { label: "New Project...", action: () => setPrompt({ title: "New Project", label: "Project name (current library will be replaced)", initial: "Untitled Project", onSubmit: (name) => { createProject(name); setPrompt(null); } }) },
        { label: "Open Project...", action: () => setShowOpen(true), shortcut: "" },
        { label: "Save Project", action: () => { saveNow(); toast("Project saved"); }, shortcut: "Ctrl+S" },
        { label: "Rename Project...", action: () => setPrompt({ title: "Rename Project", label: "Project name", initial: project.name, onSubmit: (name) => { mutate(p => { p.name = name; }); setPrompt(null); } }) },
        { sep: true },
        { label: "Import Images...", action: () => document.getElementById("px-file-input").click() },
        { label: "Import Project File...", action: () => document.getElementById("px-project-input").click() },
        { label: "Export Project File...", action: exportProjectFile },
        { sep: true },
        { label: "Export Animation / Sheet...", action: () => setShowExport(true) },
      ]
    },
    {
      label: "Edit", items: [
        { label: "Undo", action: undo, shortcut: "Ctrl+Z", disabled: !undoRef.current.length },
        { label: "Redo", action: redo, shortcut: "Ctrl+Y", disabled: !redoRef.current.length },
        { sep: true },
        { label: "Copy Frames", action: () => { clipboardRef.current = (anim ? anim.frames.filter(f => tlSel.has(f.id)) : []).map(f => ({ assetId: f.assetId, duration: f.duration, ox: f.ox, oy: f.oy })); setClipboardVer(v => v + 1); toast("Frames copied"); }, disabled: !tlSel.size },
        { label: "Paste Frames", action: () => { if (clipboardRef.current.length && anim) { mutate(p => { const a = p.animations.find(x => x.id === anim.id); a.frames.splice(frameIdx + 1, 0, ...clipboardRef.current.map(f => ({ ...f, id: uid() }))); }); } }, disabled: !clipboardRef.current.length },
        { label: "Duplicate Frames", action: () => { if (tlSel.size && anim) { mutate(p => { const a = p.animations.find(x => x.id === anim.id); const copies = a.frames.filter(f => tlSel.has(f.id)).map(f => ({ ...f, id: uid() })); const lastIdx = a.frames.reduce((acc, f, i) => tlSel.has(f.id) ? i : acc, -1); a.frames.splice(lastIdx + 1, 0, ...copies); }); } }, disabled: !tlSel.size },
        { label: "Delete Frames", action: () => { if (tlSel.size && anim) { mutate(p => { const a = p.animations.find(x => x.id === anim.id); a.frames = a.frames.filter(f => !tlSel.has(f.id)); }); setTlSel(new Set()); } }, disabled: !tlSel.size },
        { sep: true },
        { label: "Reverse Animation", action: () => { if (anim) mutate(p => { p.animations.find(x => x.id === anim.id).frames.reverse(); }); } },
        { label: "Set All Durations...", action: () => anim && setPrompt({ title: "Set All Frame Durations", label: "Duration in ms (0 = use FPS)", initial: settings.defaultDuration, type: "number", onSubmit: (v) => { mutate(p => { const a = p.animations.find(x => x.id === anim.id); for (const f of a.frames) f.duration = Math.max(0, Math.round(v)); }); setPrompt(null); } }) },
      ]
    },
    {
      label: "View", items: [
        { label: "Zoom In", action: () => setView(v => ({ ...v, zoom: clamp(v.zoom * 2, 0.05, 32) })), shortcut: "+" },
        { label: "Zoom Out", action: () => setView(v => ({ ...v, zoom: clamp(v.zoom / 2, 0.05, 32) })), shortcut: "-" },
        { label: "Actual Size (100%)", action: () => setView(v => ({ ...v, zoom: 1 })) },
        { label: "Fit to Screen", action: () => { if (anim && anim.frames.length) { const fr = anim.frames[clamp(frameIdx, 0, anim.frames.length - 1)]; getBmp(fr.assetId).then(b => setView({ zoom: clamp(Math.min(600 / b.width, 400 / b.height), 0.05, 32), panX: 0, panY: 0 })).catch(() => { }); } }, shortcut: "F" },
        { sep: true },
        { label: "Toggle Grid", action: () => setSettings(s => ({ ...s, grid: !s.grid })), shortcut: "G", checked: settings.grid },
        ...[4, 8, 16, 32, 64].map(v => ({ label: `Grid size: ${v}px`, checked: settings.gridSize === v, action: () => setSettings(s => ({ ...s, gridSize: v })) })),
        { label: "Toggle Checkerboard", checked: settings.checker, action: () => setSettings(s => ({ ...s, checker: !s.checker })) },
        { label: "Onion Skin", shortcut: "O", checked: settings.onion, action: () => setSettings(s => ({ ...s, onion: !s.onion })) },
        { label: "A/B Compare Mode", shortcut: "Ctrl+O", checked: compare, action: () => setCompare(c => !c) },
      ]
    },
    {
      label: "Animation", items: [
        { label: "Play / Pause", action: () => { if (anim && anim.frames.length) setPlaying(p => !p); }, shortcut: "Space" },
        { label: "Stop", action: () => { setPlaying(false); setFrameIdx(0); } },
        { label: "First Frame", action: () => setFrameIdx(0) },
        { label: "Previous Frame", action: () => setFrameIdx(i => clamp(i - 1, 0, Math.max(0, anim.frames.length - 1))) },
        { label: "Next Frame", action: () => setFrameIdx(i => clamp(i + 1, 0, Math.max(0, anim.frames.length - 1))) },
        { label: "Last Frame", action: () => setFrameIdx(Math.max(0, anim.frames.length - 1)) },
        { sep: true },
        { label: "New Animation...", action: newAnim },
        { label: "Duplicate Animation", action: duplicateAnim, disabled: !anim },
        { label: "Rename Animation...", action: () => anim && renameAnim(anim), disabled: !anim },
        { label: "Delete Animation", action: deleteAnim, disabled: !anim },
        { sep: true },
        { label: "Loop", checked: anim && anim.loop, action: () => anim && mutate(p => { p.animations.find(x => x.id === anim.id).loop = !anim.loop; }) },
        { label: "Ping-pong", checked: anim && anim.pingpong, action: () => anim && mutate(p => { p.animations.find(x => x.id === anim.id).pingpong = !anim.pingpong; }) },
        { label: "Set FPS...", action: () => anim && setPrompt({ title: "Animation FPS", label: "Frames per second", initial: anim.fps, type: "number", onSubmit: (v) => { if (v > 0) { mutate(p => { p.animations.find(x => x.id === anim.id).fps = Math.round(v); }); setPrompt(null); } } }) },
      ]
    },
    {
      label: "Export", items: [
        { label: "Export Animation / Sprite Sheet...", action: () => setShowExport(true) },
        { label: "Export Project File...", action: exportProjectFile },
        { label: "Import Project File...", action: () => document.getElementById("px-project-input").click() },
      ]
    },
    {
      label: "Settings", items: [
        { label: "Open Settings...", action: () => setShowSettings(true) },
        { label: "Autosave", checked: settings.autosave, action: () => setSettings(s => ({ ...s, autosave: !s.autosave })) },
      ]
    },
  ];

  return (
    <div className="h-screen w-screen flex flex-col bg-[#141518] text-zinc-200 text-xs select-none overflow-hidden"
      onDragEnter={e => { if (e.dataTransfer.types.includes("Files")) { appDragCount.current++; setDragOverApp(true); } }}
      onDragLeave={e => { appDragCount.current--; if (appDragCount.current <= 0) { appDragCount.current = 0; setDragOverApp(false); } }}
      onDragOver={e => { if (e.dataTransfer.types.includes("Files")) e.preventDefault(); }}
      onDrop={e => {
        if (e.dataTransfer.files && e.dataTransfer.files.length) {
          e.preventDefault();
          appDragCount.current = 0; setDragOverApp(false);
          addFiles(e.dataTransfer.files);
        }
      }}>
      {/* hidden inputs */}
      <input id="px-file-input" type="file" multiple accept=".png,.jpg,.jpeg,.webp,.gif,.zip" className="hidden"
        onChange={e => { if (e.target.files.length) addFiles(e.target.files); e.target.value = ""; }} />
      <input id="px-project-input" type="file" accept=".json" className="hidden"
        onChange={e => { if (e.target.files.length) importProjectFile(e.target.files[0]); e.target.value = ""; }} />

      {/* Menu bar */}
      <MenuBarExtra menus={menus} projectName={project.name} savedState={savedState}
        onUndo={undo} onRedo={redo} canUndo={undoRef.current.length > 0} canRedo={redoRef.current.length > 0}
        onNameClick={() => setPrompt({ title: "Rename Project", label: "Project name", initial: project.name, onSubmit: (name) => { mutate(p => { p.name = name; }); setPrompt(null); } })}
        onUpload={() => document.getElementById("px-file-input").click()}
        onExport={() => setShowExport(true)}
        onOpenProjects={() => setShowOpen(true)}
        onSheetImport={() => setSheetImport({ assetId: selAssets.size ? [...selAssets][0] : null })} />

      <div className="flex-1 flex min-h-0">
        <AssetBrowser
          project={project} selAssets={selAssets} setSelAssets={setSelAssets}
          onFiles={addFiles} sort={sort} setSort={setSort} search={search} setSearch={setSearch}
          grouped={grouped} setGrouped={setGrouped} activeFolder={activeFolder} setActiveFolder={setActiveFolder}
          onAddToAnimation={() => {
            if (!anim) return;
            const ordered = [...project.assets].sort(makeCmp(sort)).filter(a => selAssets.has(a.id));
            if (!ordered.length) return;
            mutate(p => {
              const a = p.animations.find(x => x.id === anim.id);
              for (const asset of ordered) a.frames.push({ id: uid(), assetId: asset.id, duration: 0, ox: 0, oy: 0 });
            });
            toast(`Added ${ordered.length} frame(s) to ${anim.name}`);
          }}
          onDeleteAssets={deleteAssets} onDuplicateAssets={duplicateAssets}
          onReorderAssets={reorderAssets}
          onMoveAssets={moveAssets}
          onNewFolder={() => setPrompt({ title: "New Folder", label: "Folder name", initial: "Folder", onSubmit: (name) => { mutate(p => { p.folders.push({ id: uid(), name }); }); setPrompt(null); } })}
          onRenameAsset={(a) => setPrompt({ title: "Rename Sprite", label: "Sprite name", initial: a.name, onSubmit: (name) => { mutate(p => { const t = p.assets.find(x => x.id === a.id); if (t) { t.name = name; t.group = groupOf(name); } }); setPrompt(null); } })}
          onOpenSheetImporter={(a) => setSheetImport({ assetId: a ? a.id : null })}
          toast={toast}
          activeAnim={anim}
        />

        <div className="flex-1 flex flex-col min-w-0 min-h-0">
          <Stage project={project} anim={anim} frameIdx={frameIdx} settings={settings}
            selAssets={selAssets} compare={compare} view={view} setView={setView} />
          <Timeline
            project={project} anim={anim} activeAnimId={anim ? anim.id : null}
            frameIdx={frameIdx} setFrameIdx={setFrameIdx}
            playing={playing} setPlaying={setPlaying}
            tlSel={tlSel} setTlSel={setTlSel}
            mutate={mutate} toast={toast} setPrompt={setPrompt}
            clipboardRef={clipboardRef} setClipboardVer={setClipboardVer}
            clipboardSize={clipboardRef.current.length}
            selAssets={selAssets} sort={sort}
            onNewAnim={newAnim} onRenameAnim={renameAnim}
            onUndo={undo} onRedo={redo}
            canUndo={undoRef.current.length > 0} canRedo={redoRef.current.length > 0}
            onionOn={settings.onion} setOnionOn={v => setSettings(s => ({ ...s, onion: v }))}
          />
        </div>

        <RightPanel
          project={project} anim={anim} activeAnimId={anim ? anim.id : null}
          frameIdx={frameIdx} tlSel={tlSel} selAssets={selAssets}
          mutate={mutate} setPrompt={setPrompt} toast={toast}
          settings={settings} setSettings={setSettings}
          onNewAnim={newAnim} onDuplicateAnim={duplicateAnim} onDeleteAnim={deleteAnim}
          onRenameAsset={(a) => setPrompt({ title: "Rename Sprite", label: "Sprite name", initial: a.name, onSubmit: (name) => { mutate(p => { const t = p.assets.find(x => x.id === a.id); if (t) { t.name = name; t.group = groupOf(name); } }); setPrompt(null); } })}
        />
      </div>

      {/* Status bar */}
      <div className="h-7 shrink-0 border-t border-[#2c2d31] bg-[#1b1c20] flex items-center gap-3 px-3 text-[11px] text-zinc-500">
        <span>{project.assets.length} sprites</span>
        <span>{project.animations.length} animations</span>
        {anim && <span>{anim.frames.length} frames in {anim.name} @ {anim.fps} fps</span>}
        <span className="flex-1" />
        {uploading && <span className="text-sky-300">{uploading}</span>}
        <span>Space: play | Arrows: frames | G: grid | O: onion | F: fit | Ctrl+Z: undo</span>
        <span className={savedState === "saved" ? "text-emerald-400" : savedState === "saving" ? "text-sky-300" : savedState === "dirty" ? "text-amber-300" : "text-red-400"}>
          {savedState === "saved" ? "Saved" : savedState === "saving" ? "Saving..." : savedState === "dirty" ? "Unsaved changes" : "Save error"}
        </span>
      </div>

      {dragOverApp && (
        <div className="fixed inset-0 z-[90] bg-sky-900/40 border-4 border-dashed border-sky-500 flex items-center justify-center pointer-events-none">
          <div className="text-lg text-sky-100 font-semibold">Drop sprite files (PNG, JPG, WEBP, GIF, ZIP)</div>
        </div>
      )}

      {prompt && <PromptModal title={prompt.title} label={prompt.label} initial={prompt.initial} type={prompt.type} onSubmit={prompt.onSubmit} onClose={() => setPrompt(null)} />}
      {showOpen && <OpenProjectDialog currentId={project.id} onClose={() => setShowOpen(false)} onLoad={loadProjectById} onDelete={deleteProjectById} />}
      {showSettings && <SettingsDialog project={project} settings={settings} setSettings={setSettings} onClose={() => setShowSettings(false)} toast={toast} />}
      {showExport && anim && <Exporter key={anim.id} project={project} anim={anim} tlSelIds={[...tlSel]} frameIdx={frameIdx} onClose={() => setShowExport(false)} toast={toast} />}
      {sheetImport && (
        <SheetImporter
          assets={project.assets}
          initialAssetId={sheetImport.assetId}
          onClose={() => setSheetImport(null)}
          toast={toast}
          onImport={(newAssets, append) => {
            const orderBase = project.assetCounter;
            const withOrder = newAssets.map((a, i) => ({ id: uid(), name: a.name, w: a.w, h: a.h, group: groupOf(a.name), folderId: activeFolder, order: orderBase + i }));
            blobStoreClearAndSet(withOrder, newAssets);
            mutate(p => {
              p.assets.push(...withOrder);
              p.assetCounter = orderBase + withOrder.length;
              if (append && anim) {
                const a = p.animations.find(x => x.id === anim.id);
                for (const na of withOrder) a.frames.push({ id: uid(), assetId: na.id, duration: 0, ox: 0, oy: 0 });
              }
            });
            toast(`Imported ${withOrder.length} sprite(s) from sheet`);
          }}
        />
      )}

      <Toasts toasts={toasts} />
    </div>
  );

  function blobStoreClearAndSet(metas, raw) {
    raw.forEach((r, i) => {
      blobStore.set(metas[i].id, r.blob);
      pendingBlobs.current.add(metas[i].id);
    });
  }
}

// ---------------- Menu bar ----------------

function MenuBarExtra({ menus, projectName, savedState, onUndo, onRedo, canUndo, canRedo, onNameClick, onUpload, onExport, onSheetImport, onOpenProjects }) {
  const [open, setOpen] = useState(-1);
  return (
    <div className="h-9 shrink-0 flex items-center px-2 gap-0.5 bg-[#202124] border-b border-[#35363a] relative z-50">
      {open >= 0 && <div className="fixed inset-0" onMouseDown={() => setOpen(-1)} />}
      {menus.map((m, i) => (
        <div key={m.label} className="relative">
          <button
            onClick={() => setOpen(open === i ? -1 : i)}
            className={`px-2.5 py-1.5 rounded text-xs ${open === i ? "bg-[#33353a] text-white" : "text-zinc-300 hover:bg-[#2a2c31]"}`}>
            {m.label}
          </button>
          {open === i && (
            <div className="absolute left-0 top-full mt-1 min-w-[230px] bg-[#26272b] border border-[#3f4046] rounded shadow-2xl py-1 z-50">
              {m.items.map((it, j) => it.sep ? (
                <div key={j} className="my-1 border-t border-[#3a3b40]" />
              ) : (
                <button key={j} disabled={it.disabled}
                  onClick={() => { setOpen(-1); if (it.action) it.action(); }}
                  className="w-full text-left px-3 py-1.5 flex justify-between gap-6 text-xs hover:bg-[#33353a] disabled:opacity-40 disabled:hover:bg-transparent">
                  <span className="flex items-center gap-1.5">
                    <span className="w-3 text-sky-400">{it.checked ? "✓" : ""}</span>
                    {it.label}
                  </span>
                  {it.shortcut ? <span className="text-zinc-500">{it.shortcut}</span> : null}
                </button>
              ))}
            </div>
          )}
        </div>
      ))}
      <div className="w-px h-5 bg-[#3c3e45] mx-2" />
      <IconBtn icon={IC.undo} title="Undo (Ctrl+Z)" onClick={onUndo} disabled={!canUndo} />
      <IconBtn icon={IC.redo} title="Redo (Ctrl+Y)" onClick={onRedo} disabled={!canRedo} />
      <div className="flex-1" />
      <button onClick={onNameClick} className="text-sm font-semibold text-zinc-200 hover:text-white px-2 py-1 rounded hover:bg-[#2a2c31]" title="Rename project">
        {projectName}
      </button>
      <div className="w-px h-5 bg-[#3c3e45] mx-2" />
      <IconBtn icon={IC.upload} title="Upload sprites" onClick={onUpload} />
      <IconBtn icon={IC.folder} title="Open project" onClick={onOpenProjects} />
      <IconBtn icon={IC.film} title="Sprite sheet slicer (uses first selected sprite)" onClick={onSheetImport} />
      <button className={`${BTN_PRIMARY} ml-1 inline-flex items-center gap-1`} onClick={onExport} title="Export animation / sprite sheet">
        <Icon path={IC.download} size={12} /> Export
      </button>
      <span className={`ml-2 text-[11px] ${savedState === "saved" ? "text-emerald-400" : savedState === "saving" ? "text-sky-300" : savedState === "dirty" ? "text-amber-300" : "text-red-400"}`}>
        {savedState === "saved" ? "Saved" : savedState === "saving" ? "Saving..." : savedState === "dirty" ? "Unsaved" : "Error"}
      </span>
    </div>
  );
}