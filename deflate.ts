// Deflate: a zopfli-style optimal-parsing compressor (written from scratch).
import { deflateSync, inflateSync } from 'node:zlib';

export { bestDeflate, deflateOptimal, zlibWrap, huffmanLengths, canonicalCodes, optimalParse, BitWriter, emitDynamic, emitFixed };
// ---------------------------------------------------------------------------
// Deflate: a zopfli-style optimal-parsing compressor (written from scratch)
// ---------------------------------------------------------------------------

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

const LEN_CODE_OF = new Int32Array(259);
for (let i = 0; i < 29; i++) {
  for (let l = LEN_BASE[i]; l <= (i === 28 ? 258 : LEN_BASE[i + 1] - 1); l++) LEN_CODE_OF[l] = i;
}
const DIST_CODE_OF = new Int32Array(32769);
for (let i = 0; i < 30; i++) {
  for (let d = DIST_BASE[i]; d <= (i === 29 ? 32768 : DIST_BASE[i + 1] - 1); d++) DIST_CODE_OF[d] = i;
}

// Fixed Huffman code lengths (RFC 1951 section 3.2.6).
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST_LEN = new Uint8Array(32).fill(5);

/** Bit writer, least-significant-bit first, into a growing byte array. */
class BitWriter {
  bytes: number[] = [];
  private bitbuf = 0;
  private bitcnt = 0;
  writeBits(value: number, count: number): void {
    this.bitbuf |= value << this.bitcnt;
    this.bitcnt += count;
    while (this.bitcnt >= 8) {
      this.bytes.push(this.bitbuf & 0xff);
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  /** Total bits written so far (whole bytes plus pending bits). */
  bitLength(): number {
    return this.bytes.length * 8 + this.bitcnt;
  }
  mark(): { n: number; buf: number; cnt: number } {
    return { n: this.bytes.length, buf: this.bitbuf, cnt: this.bitcnt };
  }
  restore(m: { n: number; buf: number; cnt: number }): void {
    this.bytes.length = m.n;
    this.bitbuf = m.buf;
    this.bitcnt = m.cnt;
  }
  writeCode(code: number, len: number): void {
    // Huffman codes are emitted most-significant-bit first: reverse them.
    let rev = 0;
    for (let i = 0; i < len; i++) {
      rev = (rev << 1) | ((code >>> i) & 1);
    }
    this.writeBits(rev, len);
  }
  finish(): Uint8Array {
    if (this.bitcnt > 0) this.bytes.push(this.bitbuf & 0xff);
    return Uint8Array.from(this.bytes);
  }
}

/**
 * Length-limited Huffman code lengths from symbol frequencies, following the
 * zlib gen_bitlen overflow repair: build the tree, cap depths at maxBits,
 * then redistribute the overflow so the Kraft sum stays valid.
 */
function huffmanLengths(freqs: Uint32Array | number[], maxBits: number): Uint8Array {
  const n = freqs.length;
  const lengths = new Uint8Array(n);
  const syms: number[] = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  // Heap of tree nodes: leaves are symbol indexes, internal nodes are >= n.
  const nodeFreq: number[] = [];
  const nodeLeft: number[] = [];
  const nodeRight: number[] = [];
  for (const s of syms) {
    nodeFreq.push(freqs[s]);
    nodeLeft.push(-1);
    nodeRight.push(-1);
  }
  // A small binary heap keyed by (freq, node id) for determinism.
  const heap: number[] = syms.map((_, i) => i);
  const less = (a: number, b: number): boolean =>
    nodeFreq[a] < nodeFreq[b] || (nodeFreq[a] === nodeFreq[b] && a < b);
  const heapify = (): void => {
    for (let i = Math.floor(heap.length / 2) - 1; i >= 0; i--) {
      let k = i;
      for (;;) {
        const l = 2 * k + 1;
        const r = l + 1;
        let m = k;
        if (l < heap.length && less(heap[l], heap[m])) m = l;
        if (r < heap.length && less(heap[r], heap[m])) m = r;
        if (m === k) break;
        const t = heap[k];
        heap[k] = heap[m];
        heap[m] = t;
        k = m;
      }
    }
  };
  heapify();
  const pop = (): number => {
    const top = heap[0];
    const last = heap.pop() as number;
    if (heap.length > 0) {
      heap[0] = last;
      let k = 0;
      for (;;) {
        const l = 2 * k + 1;
        const r = l + 1;
        let m = k;
        if (l < heap.length && less(heap[l], heap[m])) m = l;
        if (r < heap.length && less(heap[r], heap[m])) m = r;
        if (m === k) break;
        const t = heap[k];
        heap[k] = heap[m];
        heap[m] = t;
        k = m;
      }
    }
    return top;
  };
  const push = (node: number): void => {
    heap.push(node);
    let k = heap.length - 1;
    while (k > 0) {
      const p = (k - 1) >> 1;
      if (!less(heap[k], heap[p])) break;
      const t = heap[k];
      heap[k] = heap[p];
      heap[p] = t;
      k = p;
    }
  };
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    const id = nodeFreq.length;
    nodeFreq.push(nodeFreq[a] + nodeFreq[b]);
    nodeLeft.push(a);
    nodeRight.push(b);
    push(id);
  }
  const root = heap[0];
  const leafCount = syms.length; // leaf ids are 0..leafCount-1; internal ids above
  const depth = new Int32Array(nodeFreq.length);
  const stack = [root];
  depth[root] = 0;
  while (stack.length > 0) {
    const node = stack.pop() as number;
    if (node < leafCount) continue; // a leaf: nothing below it
    const d = depth[node] + 1;
    const l = nodeLeft[node];
    const r = nodeRight[node];
    depth[l] = d;
    depth[r] = d;
    stack.push(l, r);
  }
  const blCount = new Int32Array(maxBits + 1);
  let overflow = 0;
  // Leaf node ids are 0..syms.length-1 (positions in syms), not the symbols.
  for (let li = 0; li < syms.length; li++) {
    const d = depth[li];
    if (d > maxBits) {
      overflow++;
      blCount[maxBits]++;
    } else {
      blCount[d]++;
    }
  }
  // Overflow leaves come in sibling pairs; move them up the tree in pairs.
  while (overflow > 0) {
    let m = maxBits - 1;
    while (m > 0 && blCount[m] === 0) m--;
    if (m === 0) break; // cannot happen for a real Huffman tree
    blCount[m]--;
    blCount[m + 1] += 2;
    blCount[maxBits]--;
    overflow -= 2;
  }
  // Least frequent symbols take the longest lengths.
  const order = [...syms].sort((a, b) => freqs[a] - freqs[b] || a - b);
  let p = 0;
  for (let bits = maxBits; bits >= 1; bits--) {
    for (let j = 0; j < blCount[bits]; j++) lengths[order[p++]] = bits;
  }
  return lengths;
}

/** Canonical Huffman codes from code lengths. */
function canonicalCodes(lengths: Uint8Array): { codes: Uint32Array; maxLen: number } {
  const maxLen = Math.max(0, ...lengths);
  const blCount = new Int32Array(maxLen + 1);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l > 0) codes[i] = nextCode[l]++;
  }
  return { codes, maxLen };
}

interface Symbol {
  lit: number; // literal byte, 256 = end of block, or 257..285 length symbol
  len: number; // match length (0 for a literal)
  dist: number; // match distance (0 for a literal)
}

const CHAIN_DEEP = 512;
const CHAIN_GOOD_LEN = 32;
const CHAIN_GOOD_LIMIT = 128;
const NICE_LEN = 96;
const WINDOW = 32768;
const BLOCK_SIZE = 131072;

interface Parse {
  symbols: Symbol[];
  litFreq: Uint32Array;
  distFreq: Uint32Array;
}

/**
 * Shortest-path (optimal) parse of one block with the given code lengths.
 * At each position the literal and the best few matches (longest, one
 * shorter, and the closest match) are weighed in bits.
 */
function optimalParse(
  data: Uint8Array,
  start: number,
  end: number,
  litLen: Uint8Array,
  distLen: Uint8Array,
  chainDeep: number = CHAIN_DEEP,
  chainGoodLimit: number = CHAIN_GOOD_LIMIT,
  shortLens: boolean = false,
): Parse {
  const B = end - start;
  const costs = new Float64Array(B + 1).fill(Infinity);
  costs[0] = 0;
  const choiceLen = new Uint16Array(B + 1);
  const choiceDist = new Uint32Array(B + 1);
  // Cost of a match of length L (bits), by length; and of a distance D.
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) {
    const code = LEN_CODE_OF[l];
    lenCost[l] = litLen[257 + code] + LEN_EXTRA[code];
  }
  const distCost = new Float64Array(WINDOW + 1);
  for (let d = 1; d <= WINDOW; d++) {
    const code = DIST_CODE_OF[d];
    distCost[d] = distLen[code] + DIST_EXTRA[code];
  }
  const head = new Int32Array(65536).fill(-1);
  const prev = new Int32Array(B);
  const hashAt = (i: number): number =>
    ((data[start + i] << 10) ^ (data[start + i + 1] << 5) ^ data[start + i + 2]) & 0xffff;
  // Pareto-frontier scratch: candidates arrive in increasing distance
  // order, so a candidate is on the frontier exactly when its length
  // beats every earlier candidate's length (a record high). No sorting
  // and no per-position allocation is needed.
  const frontLen = new Int32Array(260);
  const frontDist = new Int32Array(260);
  // Best (smallest) distance achieving a match of each short length 3..16.
  // Short matches matter even when a longer match is available at the same
  // position: taking a short match can re-align the parse onto a long
  // match that starts a few bytes later, which the longer match would
  // overshoot. Only used when shortLens is set (small inputs, where the
  // extra transitions are affordable).
  const shortDist = new Int32Array(17);
  for (let i = 0; i < B; i++) {
    const base = costs[i];
    if (base !== Infinity) {
      const litCost = base + litLen[data[start + i]];
      if (litCost < costs[i + 1]) {
        costs[i + 1] = litCost;
        choiceLen[i + 1] = 0;
      }
      const remain = B - i;
      if (remain >= 3) {
        // Hash-chain search. Only record-high lengths are kept: the
        // chain is walked most-recent-first, so a candidate is on the
        // Pareto frontier exactly when its length beats every earlier
        // candidate's length. The longest match alone is not enough: a
        // much shorter match at a tiny distance is often cheaper, its
        // distance code costing far fewer bits.
        let nf = 0;
        const h = hashAt(i);
        let pos = head[h];
        let chain = 0;
        let chainLimit = chainDeep;
        const maxLen = remain < 258 ? remain : 258;
        let bestLen = 0;
        if (shortLens) shortDist.fill(0);
        while (pos >= 0 && chain < chainLimit) {
          const dist = i - pos;
          if (dist > WINDOW) break;
          const sPos = start + pos;
          const sCur = start + i;
          // The byte at bestLen is only a filter: a match can only beat
          // bestLen when its common prefix runs past bestLen. When the
          // filter passes, the length is measured from the start, since
          // the bytes between 3 and bestLen are not known to match here
          // (the hash only pins the first three bytes).
          if (bestLen < maxLen && data[sPos + bestLen] === data[sCur + bestLen]) {
            let l = 0;
            while (l < maxLen && data[sPos + l] === data[sCur + l]) l++;
            if (l > bestLen) {
              if (nf < 260) {
                frontLen[nf] = l;
                frontDist[nf] = dist;
                nf++;
              }
              if (shortLens) {
                // First candidate to reach a short length has the
                // smallest distance for it (the walk is
                // most-recent-first).
                const up = l < 16 ? l : 16;
                for (let k = 3; k <= up; k++) if (shortDist[k] === 0) shortDist[k] = dist;
              }
              bestLen = l;
              // A good match found: cap the search the way zlib does
              // (a quarter of the deep budget). Without one, the search
              // runs deep: a good match may hide far back.
              if (l >= CHAIN_GOOD_LEN && chainLimit > chainGoodLimit) chainLimit = chainGoodLimit;
              if (l >= NICE_LEN || l === maxLen) break;
            }
          }
          pos = prev[pos];
          chain++;
        }
        for (let j = 0; j < nf; j++) {
          const len = frontLen[j];
          const dist = frontDist[j];
          const c = base + lenCost[len] + distCost[dist];
          if (c < costs[i + len]) {
            costs[i + len] = c;
            choiceLen[i + len] = len;
            choiceDist[i + len] = dist;
          }
        }
        if (shortLens) {
          for (let len = 3; len <= 16; len++) {
            const dist = shortDist[len];
            if (dist === 0) continue;
            let dup = false;
            for (let j = 0; j < nf; j++) {
              if (frontLen[j] === len) {
                dup = true;
                break;
              }
            }
            if (dup) continue;
            const c = base + lenCost[len] + distCost[dist];
            if (c < costs[i + len]) {
              costs[i + len] = c;
              choiceLen[i + len] = len;
              choiceDist[i + len] = dist;
            }
          }
        }
      }
    }
    // Insert position i into its hash chain for later positions.
    if (i + 2 < B) {
      const h = hashAt(i);
      prev[i] = head[h];
      head[h] = i;
    }
  }
  // Backtrack.
  const symbols: Symbol[] = [];
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(32);
  let i = B;
  while (i > 0) {
    const len = choiceLen[i];
    if (len === 0) {
      const b = data[start + i - 1];
      symbols.push({ lit: b, len: 0, dist: 0 });
      litFreq[b]++;
      i--;
    } else {
      const dist = choiceDist[i];
      symbols.push({ lit: 257 + LEN_CODE_OF[len], len, dist });
      litFreq[257 + LEN_CODE_OF[len]]++;
      distFreq[DIST_CODE_OF[dist]]++;
      i -= len;
    }
  }
  symbols.reverse();
  litFreq[256] = 1;
  return { symbols, litFreq, distFreq };
}

/** Emit one block's symbols with fixed Huffman codes. */
function emitFixed(w: BitWriter, symbols: Symbol[], final: boolean): void {
  w.writeBits(final ? 1 : 0, 1);
  w.writeBits(1, 2); // BTYPE 01
  const { codes: litCodes } = canonicalCodes(FIXED_LIT_LEN);
  const { codes: distCodes } = canonicalCodes(FIXED_DIST_LEN);
  emitSymbols(w, symbols, litCodes, FIXED_LIT_LEN, distCodes, FIXED_DIST_LEN);
}

/** Emit one block's symbols with dynamic Huffman codes. */
function emitDynamic(
  w: BitWriter,
  symbols: Symbol[],
  litLen: Uint8Array,
  distLen: Uint8Array,
  final: boolean,
): void {
  w.writeBits(final ? 1 : 0, 1);
  w.writeBits(2, 2); // BTYPE 10
  // Trim trailing zero-length codes (but keep at least 257 lit and 1 dist).
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  // RLE the code lengths with symbols 0-18.
  const all: number[] = [];
  for (let i = 0; i < hlit; i++) all.push(litLen[i]);
  for (let i = 0; i < hdist; i++) all.push(distLen[i]);
  const seq: number[] = [];
  const clFreq = new Uint32Array(19);
  let j = 0;
  while (j < all.length) {
    const v = all[j];
    if (v === 0) {
      let run = 0;
      while (j + run < all.length && all[j + run] === 0) run++;
      const total = run;
      while (run >= 11) {
        const take = run > 138 ? 138 : run;
        seq.push(18, take - 11);
        clFreq[18]++;
        run -= take;
      }
      if (run >= 3) {
        seq.push(17, run - 3);
        clFreq[17]++;
        run = 0;
      }
      for (let k = 0; k < run; k++) {
        seq.push(0);
        clFreq[0]++;
      }
      j += total;
    } else {
      seq.push(v);
      clFreq[v]++;
      let run = 1;
      while (j + run < all.length && all[j + run] === v) run++;
      let remaining = run - 1; // copies still to emit after the first
      while (remaining >= 3) {
        const take = remaining > 6 ? 6 : remaining;
        seq.push(16, take - 3);
        clFreq[16]++;
        remaining -= take;
      }
      for (let k = 0; k < remaining; k++) {
        seq.push(v);
        clFreq[v]++;
      }
      j += run;
    }
  }
  const clLen = huffmanLengths(clFreq, 7);
  const { codes: clCodes } = canonicalCodes(clLen);
  const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.writeBits(hlit - 257, 5);
  w.writeBits(hdist - 1, 5);
  w.writeBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.writeBits(clLen[CL_ORDER[k]], 3);
  for (let k = 0; k < seq.length; k++) {
    const s = seq[k];
    w.writeCode(clCodes[s], clLen[s]);
    if (s === 16 || s === 17 || s === 18) {
      const extra = seq[++k];
      w.writeBits(extra, s === 16 ? 2 : s === 17 ? 3 : 7);
    }
  }
  const { codes: litCodes } = canonicalCodes(litLen);
  const { codes: distCodes } = canonicalCodes(distLen);
  emitSymbols(w, symbols, litCodes, litLen, distCodes, distLen);
}

function emitSymbols(
  w: BitWriter,
  symbols: Symbol[],
  litCodes: Uint32Array,
  litLen: Uint8Array,
  distCodes: Uint32Array,
  distLen: Uint8Array,
): void {
  for (const s of symbols) {
    if (s.len === 0) {
      w.writeCode(litCodes[s.lit], litLen[s.lit]);
    } else {
      w.writeCode(litCodes[s.lit], litLen[s.lit]);
      const li = s.lit - 257;
      if (LEN_EXTRA[li] > 0) w.writeBits(s.len - LEN_BASE[li], LEN_EXTRA[li]);
      const di = DIST_CODE_OF[s.dist];
      w.writeCode(distCodes[di], distLen[di]);
      if (DIST_EXTRA[di] > 0) w.writeBits(s.dist - DIST_BASE[di], DIST_EXTRA[di]);
    }
  }
  w.writeCode(litCodes[256], litLen[256]);
}

/** Split a symbol sequence into blocks by input-byte coverage. A trailing
 *  block smaller than half a block is merged into the one before it, so a
 *  short tail does not pay a whole extra header. */
function splitBlocks(symbols: Symbol[], blockBytes: number): Symbol[][] {
  const blocks: Symbol[][] = [];
  let cur: Symbol[] = [];
  let cover = 0;
  for (const s of symbols) {
    cur.push(s);
    cover += s.len === 0 ? 1 : s.len;
    if (cover >= blockBytes) {
      blocks.push(cur);
      cur = [];
      cover = 0;
    }
  }
  if (cur.length > 0) {
    if (blocks.length > 0 && cover < blockBytes / 2) {
      blocks[blocks.length - 1].push(...cur);
    } else {
      blocks.push(cur);
    }
  }
  return blocks;
}

function blockFreqs(symbols: Symbol[]): { litFreq: Uint32Array; distFreq: Uint32Array } {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(32);
  for (const s of symbols) {
    if (s.len === 0) litFreq[s.lit]++;
    else {
      litFreq[s.lit]++;
      distFreq[DIST_CODE_OF[s.dist]]++;
    }
  }
  litFreq[256] = 1;
  return { litFreq, distFreq };
}

// Fixed header allowance (bits) charged per block while choosing split
// points; the real header is a few hundred bits and varies little, so a
// constant keeps the split choice stable without emitting every candidate.
const ADAPTIVE_HEADER_BITS = 300;

/** Bit cost of coding a symbol range with its own Huffman tables, from
 *  the range's frequencies: symbol bits (literal/length + distance
 *  codes, plus the extra bits each length/distance code carries) plus
 *  one block header. */
function blockCostFromFreqs(litFreq: Uint32Array, distFreq: Uint32Array): number {
  const litLen = huffmanLengths(litFreq, 15);
  const distLen = distFreq.some((f) => f > 0) ? huffmanLengths(distFreq, 15) : new Uint8Array(32);
  let bits = 0;
  for (let i = 0; i < 288; i++) if (litFreq[i] > 0) bits += litFreq[i] * litLen[i];
  for (let c = 0; c < 29; c++) bits += litFreq[257 + c] * LEN_EXTRA[c];
  for (let d = 0; d < 32; d++) {
    if (distFreq[d] > 0) bits += distFreq[d] * (distLen[d] + DIST_EXTRA[d]);
  }
  return bits + ADAPTIVE_HEADER_BITS;
}

/**
 * Adaptive block split: choose split points by shortest path over a
 * coarse grid of candidate points (symbol indices where the input
 * coverage crosses a multiple of a step). Each block is costed with its
 * own Huffman tables, so splits land where the symbol statistics
 * change instead of on fixed byte boundaries. The grid is capped at
 * about 64 points so the cost matrix stays cheap.
 */
function adaptiveBlocks(symbols: Symbol[]): Symbol[][] {
  let total = 0;
  for (const s of symbols) total += s.len === 0 ? 1 : s.len;
  const step = Math.max(16384, Math.ceil(total / 64));
  const pts = [0];
  let cover = 0;
  let next = step;
  for (let k = 0; k < symbols.length; k++) {
    cover += symbols[k].len === 0 ? 1 : symbols[k].len;
    if (cover >= next) {
      pts.push(k + 1);
      next += step;
    }
  }
  if (pts[pts.length - 1] !== symbols.length) pts.push(symbols.length);
  const n = pts.length;
  // costMat[a][b] = bits to code symbols[pts[a]..pts[b]) as one block.
  // For each start a, walk forward once, accumulating frequencies, and
  // cost every end point b from the running frequencies.
  const costMat: number[][] = Array.from({ length: n }, () => new Array<number>(n).fill(0));
  for (let a = 0; a < n; a++) {
    const litFreq = new Uint32Array(288);
    const distFreq = new Uint32Array(32);
    for (let b = a + 1; b < n; b++) {
      for (let k = pts[b - 1]; k < pts[b]; k++) {
        const s = symbols[k];
        if (s.len === 0) litFreq[s.lit]++;
        else {
          litFreq[s.lit]++;
          distFreq[DIST_CODE_OF[s.dist]]++;
        }
      }
      litFreq[256] = 1;
      costMat[a][b] = blockCostFromFreqs(litFreq, distFreq);
    }
  }
  const dp = new Float64Array(n).fill(Infinity);
  const prevPt = new Int32Array(n).fill(-1);
  dp[0] = 0;
  for (let i = 1; i < n; i++) {
    for (let j = 0; j < i; j++) {
      const c = dp[j] + costMat[j][i];
      if (c < dp[i]) {
        dp[i] = c;
        prevPt[i] = j;
      }
    }
  }
  const bounds: number[] = [];
  let i = n - 1;
  while (i > 0) {
    bounds.push(pts[i]);
    i = prevPt[i];
  }
  bounds.reverse();
  const blocks: Symbol[][] = [];
  let from = 0;
  for (const to of bounds) {
    blocks.push(symbols.slice(from, to));
    from = to;
  }
  return blocks;
}

/** Emit one block, dynamic or fixed Huffman, whichever is smaller. */
function emitBlock(w: BitWriter, symbols: Symbol[], final: boolean): void {
  const { litFreq, distFreq } = blockFreqs(symbols);
  const litLen = huffmanLengths(litFreq, 15);
  const distLen = distFreq.some((f) => f > 0) ? huffmanLengths(distFreq, 15) : new Uint8Array(32);
  const mark = w.mark();
  emitDynamic(w, symbols, litLen, distLen, final);
  const dynBits = w.bitLength() - mark.n * 8;
  w.restore(mark);
  emitFixed(w, symbols, final);
  const fixBits = w.bitLength() - mark.n * 8;
  if (dynBits <= fixBits) {
    w.restore(mark);
    emitDynamic(w, symbols, litLen, distLen, final);
  }
  // Otherwise the fixed emission above already stands.
}

/** Compress `data` with the optimal-parsing deflate (no zlib header yet).
 *  The parse runs over the whole input (matches may cross block borders,
 *  as in zopfli); only the Huffman coding is split per block. */
function deflateOptimal(data: Uint8Array): Uint8Array {
  if (data.length === 0) {
    const w = new BitWriter();
    w.writeBits(1, 1);
    w.writeBits(1, 2);
    const { codes } = canonicalCodes(FIXED_LIT_LEN);
    w.writeCode(codes[256], FIXED_LIT_LEN[256]);
    return w.finish();
  }
  // Pass 1 with fixed-Huffman costs and a cheap chain search, only to get
  // frequencies; then one full re-parse with the dynamic lengths the first
  // parse's frequencies imply. Short-length matches are considered only
  // for small inputs, where the extra transitions are affordable.
  const useShort = data.length <= 1200000;
  const p1 = optimalParse(data, 0, data.length, FIXED_LIT_LEN, FIXED_DIST_LEN, 32, 16, useShort);
  const litLen = huffmanLengths(p1.litFreq, 15);
  const distLen = p1.distFreq.some((f) => f > 0) ? huffmanLengths(p1.distFreq, 15) : new Uint8Array(32);
  const p2 = optimalParse(data, 0, data.length, litLen, distLen, CHAIN_DEEP, CHAIN_GOOD_LIMIT, useShort);
  // Three ways to code the symbol sequence: an adaptive split, a fixed
  // 128 KiB split, or one block. Emit all three and keep the smallest.
  const adaptive = adaptiveBlocks(p2.symbols);
  const wAdaptive = new BitWriter();
  for (let b = 0; b < adaptive.length; b++) emitBlock(wAdaptive, adaptive[b], b === adaptive.length - 1);
  const split = splitBlocks(p2.symbols, BLOCK_SIZE);
  const wSplit = new BitWriter();
  for (let b = 0; b < split.length; b++) emitBlock(wSplit, split[b], b === split.length - 1);
  const wSingle = new BitWriter();
  emitBlock(wSingle, p2.symbols, true);
  const a = wAdaptive.finish();
  const b = wSplit.finish();
  const c = wSingle.finish();
  let best = a;
  if (b.length < best.length) best = b;
  if (c.length < best.length) best = c;
  return best;
}

/** A complete zlib stream (header 0x78 0x9c, adler-32) around raw deflate data. */
function zlibWrap(rawDeflate: Uint8Array, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(rawDeflate.length + 6);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(rawDeflate, 2);
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length; ) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) {
      a += data[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  const v = new DataView(out.buffer);
  v.setUint32(out.length - 4, ((b << 16) | a) >>> 0);
  return out;
}

/** The best deflate of `data`: my optimal parser vs zlib level 9. My stream
 *  is verified by inflating it back before it is trusted: any defect
 *  falls back to zlib, so a bad stream can never reach an answer. */
function bestDeflate(data: Uint8Array): Uint8Array {
  const zlibbed = deflateSync(data, { level: 9, memLevel: 9 });
  let mine: Uint8Array | null = null;
  try {
    const wrapped = zlibWrap(deflateOptimal(data), data);
    const back = inflateSync(wrapped);
    if (back.length === data.length && Buffer.compare(Buffer.from(back), Buffer.from(data)) === 0) {
      mine = wrapped;
    }
  } catch {
    mine = null;
  }
  if (mine !== null && mine.length <= zlibbed.length) return mine;
  return new Uint8Array(zlibbed);
}
