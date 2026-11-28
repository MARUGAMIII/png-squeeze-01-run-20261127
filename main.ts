// png-squeeze-01: a lossless PNG minimiser for 1280x720 RGBA screenshots.
//
// Strategy (all written from scratch, Node 22 stdlib only):
//   1. Decode the input PNG to RGBA.
//   2. Analyse the image (opaque? grey? how many distinct colours? a single
//      transparent key?) and try every exact form that can hold it: palette
//      (colour type 3, several entry orders), grey / grey+alpha / RGB / RGBA,
//      with a tRNS key when one exists.
//   3. For each form, screen filter choices (fixed 0-4, minimum-sum,
//      fewest-distinct-pairs, and per-row brute force against the real
//      compressor) with zlib, then re-encode the winner with a
//      zopfli-style optimal-parsing deflate written here (hash-chain LZ77,
//      shortest-path parse, length-limited dynamic Huffman, block splitting),
//      keeping whichever stream (mine or zlib level 9) is smaller.
//   4. Emit the smallest valid PNG (only IHDR / PLTE / tRNS / IDAT / IEND).
//
// Deterministic: no clock, no randomness, no environment input. The same
// input always produces the same bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';
import { bestDeflate } from './deflate.ts';

// ---------------------------------------------------------------------------
// PNG container: CRC-32, chunks, decoder, filters
// ---------------------------------------------------------------------------

const SIGNATURE = [137, 80, 78, 71, 13, 10, 26, 10];

const CRC_TABLE: Int32Array = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes: Uint8Array, start: number, end: number): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function chunk(type: string, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(12 + data.length);
  const v = new DataView(out.buffer);
  v.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  v.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}

function pngOf(chunks: Uint8Array[]): Uint8Array {
  let size = SIGNATURE.length;
  for (const c of chunks) size += c.length;
  const out = new Uint8Array(size);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const c of chunks) {
    out.set(c, at);
    at += c.length;
  }
  return out;
}

function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

const CHANNELS: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

interface Decoded {
  rgba: Uint8Array;
  width: number;
  height: number;
}

/** Decode any 8-bit, non-interlaced PNG of colour types 0, 2, 3, 4, 6. */
function decodePng(bytes: Uint8Array): Decoded {
  if (bytes.length < 8) throw new Error('short file');
  for (let i = 0; i < 8; i++) if (bytes[i] !== SIGNATURE[i]) throw new Error('bad signature');
  let at = 8;
  let width = 0;
  let height = 0;
  let colourType = -1;
  let plte: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  let idatLen = 0;
  let sawIend = false;
  while (at + 8 <= bytes.length) {
    const v = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    const len = v.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const dataStart = at + 8;
    const dataEnd = dataStart + len;
    if (dataEnd + 4 > bytes.length) throw new Error('truncated chunk');
    if (v.getUint32(dataEnd) !== crc32(bytes, at + 4, dataEnd)) throw new Error('bad CRC in ' + type);
    const data = bytes.subarray(dataStart, dataEnd);
    if (type === 'IHDR') {
      width = v.getUint32(dataStart);
      height = v.getUint32(dataStart + 4);
      if (data[8] !== 8 || data[10] !== 0 || data[11] !== 0 || data[12] !== 0) throw new Error('unsupported IHDR');
      colourType = data[9];
      if (!(colourType in CHANNELS)) throw new Error('unsupported colour type');
    } else if (type === 'PLTE') {
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
      idatLen += len;
    } else if (type === 'IEND') {
      sawIend = true;
      break;
    } else {
      throw new Error('unexpected chunk ' + type);
    }
    at = dataEnd + 4;
  }
  if (!sawIend || colourType < 0) throw new Error('no IEND/IHDR');
  const z = new Uint8Array(idatLen);
  let p = 0;
  for (const d of idat) {
    z.set(d, p);
    p += d.length;
  }
  const raw = inflateSync(z);
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  if (raw.length !== height * (stride + 1)) throw new Error('bad IDAT length');
  const samples = new Uint8Array(height * stride);
  let prev: Uint8Array | null = null;
  for (let y = 0; y < height; y++) {
    const rowStart = y * (stride + 1);
    const filter = raw[rowStart];
    const cur = raw.subarray(rowStart + 1, rowStart + 1 + stride);
    const out = samples.subarray(y * stride, (y + 1) * stride);
    unfilterRow(filter, cur, prev, bpp, out);
    prev = out;
  }
  const rgba = new Uint8Array(width * height * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    for (let i = 0, s = 0, d = 0; i < width * height; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = 255;
    }
  } else if (colourType === 0) {
    for (let i = 0, d = 0; i < width * height; i++, d += 4) {
      const g = samples[i];
      rgba[d] = g;
      rgba[d + 1] = g;
      rgba[d + 2] = g;
      rgba[d + 3] = 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < width * height; i++, s += 2, d += 4) {
      const g = samples[s];
      rgba[d] = g;
      rgba[d + 1] = g;
      rgba[d + 2] = g;
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    // colour type 3
    if (plte === null) throw new Error('palette PNG without PLTE');
    for (let i = 0, d = 0; i < width * height; i++, d += 4) {
      const idx = samples[i];
      if (idx * 3 + 2 >= plte.length) throw new Error('palette index out of range');
      rgba[d] = plte[idx * 3];
      rgba[d + 1] = plte[idx * 3 + 1];
      rgba[d + 2] = plte[idx * 3 + 2];
      rgba[d + 3] = trns !== null && idx < trns.length ? trns[idx] : 255;
    }
  }
  // tRNS key for grey / RGB: a single sample value that is transparent.
  if (trns !== null && (colourType === 0 || colourType === 2)) {
    const key = colourType === 0 ? trns[1] : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let d = 0; d < rgba.length; d += 4) {
      const v = colourType === 0 ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
      if (v === key) rgba[d + 3] = 0;
    }
  }
  return { rgba, width, height };
}

function paethPredictor(left: number, above: number, upLeft: number): number {
  const p = left + above - upLeft;
  const pa = Math.abs(p - left);
  const pb = Math.abs(p - above);
  const pc = Math.abs(p - upLeft);
  if (pa <= pb && pa <= pc) return left;
  if (pb <= pc) return above;
  return upLeft;
}

function unfilterRow(filter: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (filter === 0) {
    out.set(cur);
  } else if (filter === 1) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] + (i >= bpp ? out[i - bpp] : 0)) & 0xff;
  } else if (filter === 2) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] + (prev === null ? 0 : prev[i])) & 0xff;
  } else if (filter === 3) {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      out[i] = (cur[i] + ((a + b) >> 1)) & 0xff;
    }
  } else if (filter === 4) {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = (cur[i] + paethPredictor(a, b, c)) & 0xff;
    }
  } else {
    throw new Error('bad filter ' + filter);
  }
}

/** Filter one row of `cur` (stride samples) against `prev` into `out`. */
function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paethPredictor(a, b, c);
    }
  }
}

/** Sum of a filtered row's bytes read as signed values: the PNG spec's heuristic. */
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// ---------------------------------------------------------------------------
// Image analysis and exact forms
// ---------------------------------------------------------------------------

interface Colour {
  r: number;
  g: number;
  b: number;
  a: number;
  word: number;
  count: number;
}

interface Analysis {
  opaque: boolean;
  grey: boolean;
  colours: Colour[] | null; // null when more than 256 distinct colours
  key: number; // transparent key value, or -1 (grey: grey value; else 0xRRGGBB)
}

function analyse(rgba: Uint8Array): Analysis {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  // The single fully-transparent value the image may key by tRNS: every
  // non-opaque pixel that exact value at alpha 0, and no opaque pixel of
  // the same value. -1 when there is none.
  let key = -1;
  {
    let k = -1;
    let ok = true;
    for (let d = 0; d < rgba.length; d += 4) {
      const a = rgba[d + 3];
      if (a === 255) continue;
      if (a !== 0) {
        ok = false;
        break;
      }
      const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
      if (k === -1) k = v;
      else if (k !== v) {
        ok = false;
        break;
      }
    }
    if (ok && k !== -1) {
      for (let d = 0; d < rgba.length; d += 4) {
        if (rgba[d + 3] !== 255) continue;
        const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
        if (v === k) {
          ok = false;
          break;
        }
      }
    }
    if (ok) key = k;
  }
  let colours: Colour[] | null = null;
  if (!many) {
    colours = [...counts.entries()].map(([word, count]) => ({
      r: word & 0xff,
      g: (word >>> 8) & 0xff,
      b: (word >>> 16) & 0xff,
      a: (word >>> 24) & 0xff,
      word,
      count,
    }));
  }
  return { opaque, grey, colours, key };
}

const lumOf = (c: Colour): number => 299 * c.r + 587 * c.g + 114 * c.b;

/** Palette entry orderings. Transparent entries come first (short tRNS). */
function paletteOrder(colours: Colour[], order: string): Colour[] {
  const sorted = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lumOf(x) - lumOf(y) || x.word - y.word;
    if (order === 'count') return y.count - x.count || x.word - y.word;
    return x.word - y.word; // 'word' order; 'nearest' handled below
  });
  if (order !== 'nearest') return sorted;
  // Greedy nearest-neighbour walk in RGBA space: neighbouring entries hold
  // similar colours, so the index stream changes slowly and filters well.
  const out: Colour[] = [];
  const used = new Uint8Array(sorted.length);
  let cur = sorted[0];
  out.push(cur);
  used[0] = 1;
  for (let k = 1; k < sorted.length; k++) {
    let best = -1;
    let bestD = Infinity;
    for (let i = 0; i < sorted.length; i++) {
      if (used[i]) continue;
      const c = sorted[i];
      const dr = c.r - cur.r;
      const dg = c.g - cur.g;
      const db = c.b - cur.b;
      const da = (c.a - cur.a) * 4;
      const d = dr * dr + dg * dg + db * db + da * da;
      if (d < bestD) {
        bestD = d;
        best = i;
      }
    }
    cur = sorted[best];
    used[best] = 1;
    out.push(cur);
  }
  return out;
}

interface Form {
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
}

function paletteForm(rgba: Uint8Array, colours: Colour[], order: string): Form {
  const entries = paletteOrder(colours, order);
  const index = new Map<number, number>();
  entries.forEach((c, i) => index.set(c.word, i));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]) as number;
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

/** Every exact form the image can be written in. */
function formsOf(rgba: Uint8Array, an: Analysis): Form[] {
  const forms: Form[] = [];
  if (an.colours !== null) {
    for (const order of ['count', 'luminance', 'nearest']) {
      forms.push(paletteForm(rgba, an.colours, order));
    }
    if (an.grey) {
      // A grey image with few colours also fits colour type 0 directly.
      forms.push({ colourType: 0, bpp: 1, samples: samplesOf(rgba, 0), plte: null, trns: null });
    } else {
      return forms; // palette holds it in a third of the bytes of RGB or less
    }
  }
  let ct: number;
  let trns: Uint8Array | null = null;
  if (an.grey) {
    ct = an.opaque || an.key !== -1 ? 0 : 4;
    if (an.key !== -1) trns = Uint8Array.of(0, an.key);
  } else {
    ct = an.opaque || an.key !== -1 ? 2 : 6;
    if (an.key !== -1) {
      trns = Uint8Array.of(0, an.key >>> 16, 0, (an.key >>> 8) & 0xff, 0, an.key & 0xff);
    }
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct] as number;
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}

const chunkBytes = (form: Form): number =>
  (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// ---------------------------------------------------------------------------
// Filtered data: fixed filters, minimum-sum, fewest-pairs, per-row brute force
// ---------------------------------------------------------------------------

const BRUTE_CONTEXT = 32768;

/** Fewest-distinct-byte-pairs cost of a filtered row. */
function pairsOf(row: Uint8Array, seen: Uint32Array, stamp: number): number {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

type Choice = number | 'minsum' | 'pairs' | 'brute';

function filtered(samples: Uint8Array, width: number, height: number, bpp: number, choice: Choice, raw?: Uint8Array): Uint8Array {
  const stride = width * bpp;
  const out = raw ?? new Uint8Array(height * (stride + 1));
  const trial: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      out[at] = choice;
      filterRow(choice, cur, prev, bpp, out.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = out.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    out.set(trial[type], at);
  }
  return out;
}


// ---------------------------------------------------------------------------
// Screening: pick the smallest exact form + filter, then compress it best
// ---------------------------------------------------------------------------

const SCREEN = { level: 6, memLevel: 8 } as const;

interface Candidate {
  form: Form;
  choice: Choice;
  data: Uint8Array;
  bytes: number; // zlib level-6 bytes + PLTE/tRNS chunk bytes
}

function pngOfForm(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const chunks: Uint8Array[] = [chunk('IHDR', ihdrOf(width, height, form.colourType))];
  if (form.plte !== null) chunks.push(chunk('PLTE', form.plte));
  if (form.trns !== null) chunks.push(chunk('tRNS', form.trns));
  chunks.push(chunk('IDAT', idat));
  chunks.push(chunk('IEND', new Uint8Array(0)));
  return pngOf(chunks);
}

/** The screen's winner for an image: its form, filter choice, filtered data
 *  and screened size (zlib level 6 + PLTE/tRNS chunk bytes). */
function screenBest(rgba: Uint8Array, width: number, height: number): Candidate {
  const an = analyse(rgba);
  const forms = formsOf(rgba, an);
  const overhead = (form: Form): number => chunkBytes(form);
  let best: Candidate | null = null;
  const consider = (form: Form, choice: Choice): void => {
    const data = filtered(form.samples, width, height, form.bpp, choice);
    const bytes = deflateSync(data, SCREEN).length + overhead(form);
    if (best === null || bytes < best.bytes) best = { form, choice, data, bytes };
  };
  for (const form of forms) {
    if (form.colourType === 3) {
      consider(form, 0);
      consider(form, 'minsum');
      consider(form, 'pairs');
    } else {
      for (const c of [0, 1, 2, 3, 4] as const) consider(form, c);
      consider(form, 'minsum');
      consider(form, 'pairs');
    }
  }
  // Per-row brute force on the winning form: each row the filter whose
  // short deflate (with the previous 32 KiB as dictionary) is smallest.
  if (best !== null) {
    const bruteData = filtered(best.form.samples, width, height, best.form.bpp, 'brute');
    const bruteBytes = deflateSync(bruteData, SCREEN).length + overhead(best.form);
    if (bruteBytes < best.bytes) best = { form: best.form, choice: 'brute', data: bruteData, bytes: bruteBytes };
  }
  return best as Candidate;
}

/** The smallest PNG of an RGBA image, by the screen + the best deflate. */
function squeeze(rgba: Uint8Array, width: number, height: number): Uint8Array {
  const winner = screenBest(rgba, width, height);
  const idat = bestDeflate(winner.data);
  return pngOfForm(width, height, winner.form, idat);
}

// ---------------------------------------------------------------------------
// Entry point: /input/<id>/image.png -> /output/<id>/image.png
// ---------------------------------------------------------------------------

import { pathToFileURL } from 'node:url';

export { squeeze, decodePng, analyse, formsOf, filtered, screenBest };

function main(): void {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'image.png'), squeeze(image.rgba, image.width, image.height));
  }
}

// Only run when executed directly (node main.ts); importing this module for
// tests must not run the entry point.
if (process.argv[1] !== undefined && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main();
}
