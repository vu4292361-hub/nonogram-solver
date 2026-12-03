// Nonogram solver: Order-Encoding 3-CNF + CSR Binary/Ternary CDCL + Dynamic Bound Shaving +
// Conflict-Analysis Vivification + Tarjan ELS + Multi-Round Shared Budget Pool + Symmetry Relay.
// Strictly deterministic (work-budgeted by propagations, zero clock/random). Node 22 erasable TS.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const GLOBAL_BUDGET = 125_000_000; // Deterministic propagation budget across all 10 puzzles (never uses wall clock)
const UNDEF = -1;
type Puzzle = { width: number; height: number; rows: number[][]; cols: number[][] };

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split(/\r?\n/);
  const parts = lines[0]!.trim().split(/\s+/).map(Number);
  const width = parts[0]!, height = parts[1]!;
  const clue = (l: string): number[] => {
    const t = l.trim();
    return t === '' || t === '0' ? [] : t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]!));
  const cols: number[][] = [];
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]!));
  return { width, height, rows, cols };
}

function luby(i: number): number {
  let sz = 1, sq = 0;
  while (sz < i + 1) { sq++; sz = 2 * sz + 1; }
  while (sz - 1 !== i) { sz = (sz - 1) >>> 1; sq--; i %= sz; }
  return 1 << sq;
}

class Solver {
  nVars: number; cellCount: number; blockRanges: [number, number][];
  val: Int8Array; level: Int32Array; reason: Int32Array; rLit1: Int32Array; rLit2: Int32Array;
  phase: Int8Array; targetPhase: Int8Array; bestTrail = 0; repLit: Int32Array;
  trail: Int32Array; trailLim: Int32Array; trailTop = 0; qHead = 0; dLevel = 0;
  origBinA: number[] = []; origBinB: number[] = [];
  origTerA: number[] = []; origTerB: number[] = []; origTerC: number[] = [];
  binOff!: Int32Array; binDat!: Int32Array; terOff!: Int32Array; terDat!: Int32Array;
  dynBin: number[][]; pool: Int32Array; poolTop = 0; learnts: number[] = []; watches: number[][];
  activity: Float64Array; varInc = 1.0; heap: Int32Array; heapPos: Int32Array; heapSize = 0;
  seen: Uint8Array; learntLits: number[] = []; toClear: number[] = []; minStack: number[] = [];
  lbdMark: Int32Array; lbdStamp = 0; pStamp: Int32Array; pVal: Int8Array; curPStamp = 0;
  conflicts = 0; propagations = 0; unsat = false; solved = false; initialized = false;
  conflL0 = 0; conflL1 = 0; conflL2 = 0; lastCompactLvl0 = 0; totalMerged = 0;
  conflSinceRestart = 0; fastLbd = 0; slowLbd = 0; trailAvg = 0;
  nextReduce = 2000; nextRephase = 1000; rephaseCount = 0;
  inprocStep = 3000; nextInproc = 3000; curShaveBudget = 400_000;
  decay = 0.80; plateau = 0; useLuby = false; lubyIdx = 0; nextLuby = 32; lastLBD = 0;

  constructor(nVars: number, cellCount: number, blockRanges: [number, number][]) {
    this.nVars = nVars; this.cellCount = cellCount; this.blockRanges = blockRanges;
    this.val = new Int8Array(nVars).fill(UNDEF);
    this.level = new Int32Array(nVars); this.reason = new Int32Array(nVars).fill(-1);
    this.rLit1 = new Int32Array(nVars); this.rLit2 = new Int32Array(nVars);
    this.phase = new Int8Array(nVars); this.targetPhase = new Int8Array(nVars);
    this.repLit = new Int32Array(nVars * 2);
    for (let l = 0; l < nVars * 2; l++) this.repLit[l] = l;
    this.trail = new Int32Array(nVars + 4); this.trailLim = new Int32Array(nVars + 4);
    this.dynBin = Array.from({ length: nVars * 2 }, () => []);
    this.watches = Array.from({ length: nVars * 2 }, () => []);
    this.pool = new Int32Array(1 << 18);
    this.activity = new Float64Array(nVars);
    this.heap = new Int32Array(nVars); this.heapPos = new Int32Array(nVars).fill(-1);
    this.seen = new Uint8Array(nVars); this.lbdMark = new Int32Array(nVars + 4);
    this.pStamp = new Int32Array(nVars); this.pVal = new Int8Array(nVars);
  }

  findRep(lit: number): number {
    let r = lit;
    while (this.repLit[r] !== r) r = this.repLit[r]!;
    let cur = lit;
    while (cur !== r) { const nxt = this.repLit[cur]!; this.repLit[cur] = r; cur = nxt; }
    return r;
  }

  enqueue(lit: number, reason: number, r1 = 0, r2 = 0): boolean {
    const v = lit >>> 1, target = (lit & 1) ^ 1, cur = this.val[v]!;
    if (cur !== UNDEF) return cur === target;
    this.val[v] = target; this.level[v] = this.dLevel;
    this.reason[v] = reason; this.rLit1[v] = r1; this.rLit2[v] = r2;
    this.trail[this.trailTop++] = lit;
    return true;
  }

  litVal(lit: number): number {
    const v = this.val[lit >>> 1]!;
    return v === UNDEF ? UNDEF : v ^ (lit & 1);
  }

  addClause(lits: number[]): boolean {
    if (this.unsat) return false;
    let j = 0;
    for (let i = 0; i < lits.length; i++) {
      const l = lits[i]!, lv = this.litVal(l);
      if (lv === 1) return true;
      if (lv === 0) continue;
      let dup = false;
      for (let k = 0; k < j; k++) { if (lits[k] === l) { dup = true; break; } if (lits[k] === (l ^ 1)) return true; }
      if (!dup) lits[j++] = l;
    }
    if (j === 0) { this.unsat = true; return false; }
    if (j === 1) { if (!this.enqueue(lits[0]!, -1)) { this.unsat = true; return false; } return true; }
    if (j === 2) { this.origBinA.push(lits[0]!); this.origBinB.push(lits[1]!); return true; }
    if (j === 3) { this.origTerA.push(lits[0]!); this.origTerB.push(lits[1]!); this.origTerC.push(lits[2]!); return true; }
    this.ensurePool(j + 2);
    const off = this.poolTop;
    this.pool[this.poolTop++] = j; this.pool[this.poolTop++] = 0;
    for (let i = 0; i < j; i++) this.pool[this.poolTop++] = lits[i]!;
    this.watches[lits[0]! ^ 1]!.push(off, lits[1]!); this.watches[lits[1]! ^ 1]!.push(off, lits[0]!);
    return true;
  }

  addDynBin(a: number, b: number): void {
    const la = this.dynBin[a ^ 1]!;
    if (la.length < 48 && !la.includes(b)) { la.push(b); this.dynBin[b ^ 1]!.push(a); }
  }

  decomposeELS(): number {
    const L = this.nVars * 2;
    const dfn = new Int32Array(L), low = new Int32Array(L), onSt = new Uint8Array(L);
    const comp = new Int32Array(L).fill(-1), st = new Int32Array(L);
    const callNode = new Int32Array(L), callEdge = new Int32Array(L), callPhase = new Uint8Array(L);
    let stTop = 0, timer = 0, nComp = 0;
    const binOff = this.binOff, binDat = this.binDat, dynBin = this.dynBin;

    for (let root = 0; root < L; root++) {
      if (dfn[root] !== 0 || this.litVal(root) !== UNDEF || this.repLit[root] !== root) continue;
      let sp = 0;
      dfn[root] = low[root] = ++timer; st[stTop++] = root; onSt[root] = 1;
      callNode[0] = root; callEdge[0] = binOff[root]!; callPhase[0] = 0;
      while (sp >= 0) {
        const u = callNode[sp]!; let v = -1;
        if (callPhase[sp] === 0) {
          const end = binOff[u + 1]!;
          while (callEdge[sp]! < end) { const c = binDat[callEdge[sp]!++]!; if (this.litVal(c) === UNDEF && this.repLit[c] === c) { v = c; break; } }
          if (v === -1) { callPhase[sp] = 1; callEdge[sp] = 0; }
        }
        if (v === -1 && callPhase[sp] === 1) {
          const db = dynBin[u]!;
          while (callEdge[sp]! < db.length) { const c = db[callEdge[sp]!++]!; if (this.litVal(c) === UNDEF && this.repLit[c] === c) { v = c; break; } }
        }
        if (v !== -1) {
          if (dfn[v] === 0) {
            dfn[v] = low[v] = ++timer; st[stTop++] = v; onSt[v] = 1;
            sp++; callNode[sp] = v; callEdge[sp] = binOff[v]!; callPhase[sp] = 0;
          } else if (onSt[v] && dfn[v]! < low[u]!) low[u] = dfn[v]!;
        } else {
          if (low[u] === dfn[u]) {
            while (true) { const x = st[--stTop]!; onSt[x] = 0; comp[x] = nComp; if (x === u) break; }
            nComp++;
          }
          sp--;
          if (sp >= 0) { const par = callNode[sp]!; if (low[u]! < low[par]!) low[par] = low[u]!; }
        }
      }
    }

    const compRep = new Int32Array(nComp).fill(-1);
    let merged = 0;
    for (let v = 0; v < this.nVars; v++) {
      const p = v << 1, np = p | 1;
      if (this.val[v] !== UNDEF || this.repLit[p] !== p) continue;
      const cp = comp[p]!, cnp = comp[np]!;
      if (cp !== -1 && cp === cnp) { this.unsat = true; return -1; }
      if (cp !== -1) {
        if (compRep[cp] === -1) {
          if (cnp === -1 || compRep[cnp] === -1) { compRep[cp] = p; if (cnp !== -1) compRep[cnp] = np; }
          else { const t = compRep[cnp]! ^ 1; if (t !== p) { this.repLit[p] = t; this.repLit[np] = t ^ 1; merged++; } }
        } else {
          const t = compRep[cp]!;
          if (t !== p) { this.repLit[p] = t; this.repLit[np] = t ^ 1; merged++; }
        }
      }
    }
    if (merged === 0) return 0;
    this.totalMerged += merged;

    const pool = this.pool;
    for (let idx = 0; idx < this.learnts.length; idx++) {
      const off = this.learnts[idx]!, len = pool[off]!;
      if (len === 0) continue;
      const cStart = off + 2;
      let changed = false;
      for (let k = cStart, end = cStart + len; k < end; k++) { const l = pool[k]!; if (this.findRep(l) !== l) { changed = true; break; } }
      if (!changed) continue;
      const nl: number[] = []; let taut = false;
      for (let k = cStart, end = cStart + len; k < end; k++) {
        const rl = this.findRep(pool[k]!), lv = this.litVal(rl);
        if (lv === 1) { taut = true; break; }
        if (lv === 0) continue;
        let dup = false;
        for (let t = 0; t < nl.length; t++) { if (nl[t] === rl) { dup = true; break; } if (nl[t] === (rl ^ 1)) { taut = true; break; } }
        if (taut) break;
        if (!dup) nl.push(rl);
      }
      pool[off] = 0;
      if (taut) continue;
      if (nl.length === 0) { this.unsat = true; return -1; }
      if (nl.length === 1) { if (!this.enqueue(nl[0]!, -1)) { this.unsat = true; return -1; } }
      else if (nl.length === 2) { this.origBinA.push(nl[0]!); this.origBinB.push(nl[1]!); }
      else {
        const meta = pool[off + 1]!;
        this.ensurePool(nl.length + 2);
        const noff = this.poolTop;
        this.pool[this.poolTop++] = nl.length; this.pool[this.poolTop++] = meta;
        for (let k = 0; k < nl.length; k++) this.pool[this.poolTop++] = nl[k]!;
        this.watches[nl[0]! ^ 1]!.push(noff, nl[1]!); this.watches[nl[1]! ^ 1]!.push(noff, nl[0]!);
        this.learnts[idx] = noff;
      }
    }
    return merged;
  }

  compactStatic(): boolean {
    const L = this.nVars * 2;
    for (let p = 0; p < L; p++) {
      const db = this.dynBin[p]!;
      for (let i = 0; i < db.length; i++) { const q = db[i]!, a = p ^ 1; if (a < q) { this.origBinA.push(a); this.origBinB.push(q); } }
      db.length = 0;
    }
    let tw = 0;
    for (let i = 0; i < this.origTerA.length; i++) {
      const a = this.findRep(this.origTerA[i]!), b = this.findRep(this.origTerB[i]!), c = this.findRep(this.origTerC[i]!);
      if (a === (b ^ 1) || a === (c ^ 1) || b === (c ^ 1)) continue;
      const va = this.litVal(a), vb = this.litVal(b), vc = this.litVal(c);
      if (va === 1 || vb === 1 || vc === 1) continue;
      if (a === b) {
        if (va === 0) { if (vc === 0 || !this.enqueue(c, -1)) { this.unsat = true; return false; } }
        else if (vc === 0 || a === c) { if (!this.enqueue(a, -1)) { this.unsat = true; return false; } }
        else { this.origBinA.push(a); this.origBinB.push(c); }
        continue;
      }
      if (a === c || b === c) {
        if (va === 0) { if (vb === 0 || !this.enqueue(b, -1)) { this.unsat = true; return false; } }
        else if (vb === 0) { if (!this.enqueue(a, -1)) { this.unsat = true; return false; } }
        else { this.origBinA.push(a); this.origBinB.push(b); }
        continue;
      }
      if (va === 0) {
        if (vb === 0) { if (vc === 0 || !this.enqueue(c, -1)) { this.unsat = true; return false; } }
        else if (vc === 0) { if (!this.enqueue(b, -1)) { this.unsat = true; return false; } }
        else { this.origBinA.push(b); this.origBinB.push(c); }
      } else if (vb === 0) {
        if (vc === 0) { if (!this.enqueue(a, -1)) { this.unsat = true; return false; } }
        else { this.origBinA.push(a); this.origBinB.push(c); }
      } else if (vc === 0) {
        this.origBinA.push(a); this.origBinB.push(b);
      } else { this.origTerA[tw] = a; this.origTerB[tw] = b; this.origTerC[tw] = c; tw++; }
    }
    this.origTerA.length = tw; this.origTerB.length = tw; this.origTerC.length = tw;

    let bw = 0;
    for (let i = 0; i < this.origBinA.length; i++) {
      const a = this.findRep(this.origBinA[i]!), b = this.findRep(this.origBinB[i]!);
      if (a === (b ^ 1)) continue;
      const va = this.litVal(a), vb = this.litVal(b);
      if (va === 1 || vb === 1) continue;
      if (a === b) { if (va === 0 || !this.enqueue(a, -1)) { this.unsat = true; return false; } continue; }
      if (va === 0) { if (vb === 0 || !this.enqueue(b, -1)) { this.unsat = true; return false; } }
      else if (vb === 0) { if (!this.enqueue(a, -1)) { this.unsat = true; return false; } }
      else { this.origBinA[bw] = a; this.origBinB[bw] = b; bw++; }
    }
    this.origBinA.length = bw; this.origBinB.length = bw;

    const bCnt = new Int32Array(L);
    for (let i = 0; i < bw; i++) { bCnt[this.origBinA[i]! ^ 1]!++; bCnt[this.origBinB[i]! ^ 1]!++; }
    const bOff = new Int32Array(L + 1);
    for (let i = 0; i < L; i++) bOff[i + 1] = bOff[i]! + bCnt[i]!;
    const bDat = new Int32Array(bOff[L]!);
    const bCur = bOff.slice(0, L);
    for (let i = 0; i < bw; i++) { const a = this.origBinA[i]!, b = this.origBinB[i]!; bDat[bCur[a ^ 1]!++] = b; bDat[bCur[b ^ 1]!++] = a; }
    const dupMark = new Int32Array(L), bOff2 = new Int32Array(L + 1);
    let dStamp = 0, writePos = 0;
    for (let p = 0; p < L; p++) {
      dStamp++; bOff2[p] = writePos;
      for (let k = bOff[p]!, end = bOff[p + 1]!; k < end; k++) { const q = bDat[k]!; if (dupMark[q] !== dStamp) { dupMark[q] = dStamp; bDat[writePos++] = q; } }
    }
    bOff2[L] = writePos;
    this.binOff = bOff2; this.binDat = bDat.subarray(0, writePos);

    const tCnt = new Int32Array(L);
    for (let i = 0; i < tw; i++) { tCnt[this.origTerA[i]! ^ 1]! += 2; tCnt[this.origTerB[i]! ^ 1]! += 2; tCnt[this.origTerC[i]! ^ 1]! += 2; }
    const tOff = new Int32Array(L + 1);
    for (let i = 0; i < L; i++) tOff[i + 1] = tOff[i]! + tCnt[i]!;
    const tDat = new Int32Array(tOff[L]!);
    const tCur = tOff.slice(0, L);
    for (let i = 0; i < tw; i++) {
      const a = this.origTerA[i]!, b = this.origTerB[i]!, c = this.origTerC[i]!;
      let k = tCur[a ^ 1]!; tDat[k] = b; tDat[k + 1] = c; tCur[a ^ 1] = k + 2;
      k = tCur[b ^ 1]!; tDat[k] = a; tDat[k + 1] = c; tCur[b ^ 1] = k + 2;
      k = tCur[c ^ 1]!; tDat[k] = a; tDat[k + 1] = b; tCur[c ^ 1] = k + 2;
    }
    this.terOff = tOff; this.terDat = tDat;

    if (this.poolTop > 1_500_000) {
      const oldPool = this.pool;
      let needed = 0;
      for (let idx = 0; idx < this.learnts.length; idx++) { const len = oldPool[this.learnts[idx]!]!; if (len > 0) needed += len + 2; }
      const newPool = new Int32Array(Math.max(1 << 18, needed * 2));
      let npTop = 0;
      for (let l = 0; l < L; l++) this.watches[l]!.length = 0;
      const newLearnts: number[] = [];
      for (let idx = 0; idx < this.learnts.length; idx++) {
        const off = this.learnts[idx]!, len = oldPool[off]!;
        if (len === 0) continue;
        const noff = npTop;
        newPool[npTop++] = len; newPool[npTop++] = oldPool[off + 1]!;
        for (let k = 0; k < len; k++) newPool[npTop++] = oldPool[off + 2 + k]!;
        this.watches[newPool[noff + 2]! ^ 1]!.push(noff, newPool[noff + 3]!);
        this.watches[newPool[noff + 3]! ^ 1]!.push(noff, newPool[noff + 2]!);
        newLearnts.push(noff);
      }
      this.pool = newPool; this.poolTop = npTop; this.learnts = newLearnts;
    } else {
      const pool = this.pool;
      for (let l = 0; l < L; l++) {
        const ws = this.watches[l]!; if (ws.length === 0) continue;
        let j = 0;
        for (let i = 0; i < ws.length; i += 2) { const off = ws[i]!; if (pool[off]! > 0) { ws[j++] = off; ws[j++] = ws[i + 1]!; } }
        ws.length = j;
      }
    }
    this.lastCompactLvl0 = this.trailTop;
    return this.propagate() === -1;
  }

  ensurePool(need: number): void {
    if (this.poolTop + need <= this.pool.length) return;
    let cap = this.pool.length; while (cap < this.poolTop + need) cap <<= 1;
    const next = new Int32Array(cap); next.set(this.pool.subarray(0, this.poolTop)); this.pool = next;
  }
  heapGreater(a: number, b: number): boolean { const da = this.activity[a]!, db = this.activity[b]!; return da !== db ? da > db : a < b; }
  heapSiftUp(i: number): void {
    const h = this.heap, pos = this.heapPos, v = h[i]!;
    while (i > 0) { const p = (i - 1) >>> 1, pv = h[p]!; if (!this.heapGreater(v, pv)) break; h[i] = pv; pos[pv] = i; i = p; }
    h[i] = v; pos[v] = i;
  }
  heapSiftDown(i: number): void {
    const h = this.heap, pos = this.heapPos, n = this.heapSize, v = h[i]!;
    while (true) {
      let c = (i << 1) + 1; if (c >= n) break;
      if (c + 1 < n && this.heapGreater(h[c + 1]!, h[c]!)) c++;
      const cv = h[c]!; if (!this.heapGreater(cv, v)) break;
      h[i] = cv; pos[cv] = i; i = c;
    }
    h[i] = v; pos[v] = i;
  }
  heapInsert(v: number): void {
    if (this.heapPos[v] !== -1 || this.repLit[v << 1] !== (v << 1)) return;
    const i = this.heapSize++; this.heap[i] = v; this.heapPos[v] = i; this.heapSiftUp(i);
  }
  heapPop(): number {
    const v = this.heap[0]!; this.heapPos[v] = -1; this.heapSize--;
    if (this.heapSize > 0) { const last = this.heap[this.heapSize]!; this.heap[0] = last; this.heapPos[last] = 0; this.heapSiftDown(0); }
    return v;
  }
  initHeap(): void {
    this.heapSize = 0; this.heapPos.fill(-1);
    for (let v = 0; v < this.nVars; v++) if (this.val[v] === UNDEF && this.repLit[v << 1] === (v << 1)) this.heapInsert(v);
  }
  bumpVar(v: number): void {
    const a = (this.activity[v] = this.activity[v]! + this.varInc);
    if (a > 1e100) { for (let i = 0; i < this.nVars; i++) this.activity[i]! *= 1e-100; this.varInc *= 1e-100; }
    const p = this.heapPos[v]!; if (p !== -1) this.heapSiftUp(p);
  }

  reseedFrontier(): void {
    for (let v = 0; v < this.nVars; v++) this.activity[v]! *= 1e-4;
    this.varInc = 1.0;
    for (let b = 0; b < this.blockRanges.length; b++) {
      const [vs, ve] = this.blockRanges[b]!;
      let rem = 0;
      for (let v = vs; v < ve; v++) if (this.litVal(this.findRep(v << 1)) === UNDEF) rem++;
      if (rem > 0) {
        const w = 10.0 / (rem + 1);
        for (let v = vs; v < ve; v++) { const rv = this.findRep(v << 1) >>> 1; if (this.val[rv] === UNDEF) this.activity[rv]! += w; }
      }
    }
    this.initHeap();
  }

  propagate(skipClause = -1): number {
    const val = this.val, level = this.level, reason = this.reason;
    const rLit1 = this.rLit1, rLit2 = this.rLit2, trail = this.trail;
    const binOff = this.binOff, binDat = this.binDat, terOff = this.terOff, terDat = this.terDat;
    const dynBin = this.dynBin, watches = this.watches, pool = this.pool, dLevel = this.dLevel;
    while (this.qHead < this.trailTop) {
      const p = trail[this.qHead++]!;
      this.propagations++;
      for (let k = binOff[p]!, end = binOff[p + 1]!; k < end; k++) {
        const q = binDat[k]!, vi = q >>> 1, vq = val[vi]!, tgt = (q & 1) ^ 1;
        if (vq === UNDEF) { val[vi] = tgt; level[vi] = dLevel; reason[vi] = -2; rLit1[vi] = p; trail[this.trailTop++] = q; }
        else if (vq !== tgt) { this.conflL0 = p ^ 1; this.conflL1 = q; this.qHead = this.trailTop; return -2; }
      }
      const db = dynBin[p]!;
      for (let i = 0, bl = db.length; i < bl; i++) {
        const q = db[i]!, vi = q >>> 1, vq = val[vi]!, tgt = (q & 1) ^ 1;
        if (vq === UNDEF) { val[vi] = tgt; level[vi] = dLevel; reason[vi] = -2; rLit1[vi] = p; trail[this.trailTop++] = q; }
        else if (vq !== tgt) { this.conflL0 = p ^ 1; this.conflL1 = q; this.qHead = this.trailTop; return -2; }
      }
      for (let k = terOff[p]!, end = terOff[p + 1]!; k < end; k += 2) {
        const u = terDat[k]!, v = terDat[k + 1]!;
        const vu = val[u >>> 1]!; if (vu !== UNDEF && (vu ^ (u & 1)) === 1) continue;
        const vv = val[v >>> 1]!; if (vv !== UNDEF && (vv ^ (v & 1)) === 1) continue;
        if (vu === UNDEF) {
          if (vv !== UNDEF) { const ui = u >>> 1; val[ui] = (u & 1) ^ 1; level[ui] = dLevel; reason[ui] = -3; rLit1[ui] = p; rLit2[ui] = v ^ 1; trail[this.trailTop++] = u; }
        } else if (vv === UNDEF) {
          const vi = v >>> 1; val[vi] = (v & 1) ^ 1; level[vi] = dLevel; reason[vi] = -3; rLit1[vi] = p; rLit2[vi] = u ^ 1; trail[this.trailTop++] = v;
        } else { this.conflL0 = p ^ 1; this.conflL1 = u; this.conflL2 = v; this.qHead = this.trailTop; return -3; }
      }
      const ws = watches[p]!, wLen = ws.length;
      if (wLen === 0) continue;
      const falseLit = p ^ 1;
      let i = 0, j = 0;
      while (i < wLen) {
        const off = ws[i++]!, blocker = ws[i++]!;
        if (off === skipClause) { ws[j++] = off; ws[j++] = blocker; continue; }
        const bv = val[blocker >>> 1]!;
        if (bv !== UNDEF && (bv ^ (blocker & 1)) === 1) { ws[j++] = off; ws[j++] = blocker; continue; }
        const len = pool[off]!; if (len === 0) continue;
        const cStart = off + 2;
        if (pool[cStart] === falseLit) { pool[cStart] = pool[cStart + 1]!; pool[cStart + 1] = falseLit; }
        const first = pool[cStart]!, fv = val[first >>> 1]!;
        if (fv !== UNDEF && (fv ^ (first & 1)) === 1) { ws[j++] = off; ws[j++] = first; continue; }
        let found = false;
        for (let k = cStart + 2, end = cStart + len; k < end; k++) {
          const lit = pool[k]!, lv = val[lit >>> 1]!;
          if (lv === UNDEF || (lv ^ (lit & 1)) === 1) { pool[cStart + 1] = lit; pool[k] = falseLit; watches[lit ^ 1]!.push(off, first); found = true; break; }
        }
        if (found) continue;
        ws[j++] = off; ws[j++] = first;
        if (fv === UNDEF) { const v = first >>> 1; val[v] = (first & 1) ^ 1; level[v] = dLevel; reason[v] = off; trail[this.trailTop++] = first; }
        else { while (i < wLen) { ws[j++] = ws[i++]!; ws[j++] = ws[i++]!; } ws.length = j; this.qHead = this.trailTop; return off; }
      }
      ws.length = j;
    }
    return -1;
  }

  backtrack(lvl: number, savePhase = true, insertHeap = true): void {
    if (this.dLevel <= lvl) return;
    const lim = this.trailLim[lvl]!, trail = this.trail, val = this.val, phase = this.phase;
    for (let i = this.trailTop - 1; i >= lim; i--) {
      const v = trail[i]! >>> 1;
      if (savePhase) phase[v] = val[v]!;
      val[v] = UNDEF;
      if (insertHeap) this.heapInsert(v);
    }
    this.trailTop = lim; this.qHead = lim; this.dLevel = lvl;
  }

  collectDecisionSubset(confl: number, impliedLit = -1): number[] {
    const seen = this.seen, level = this.level, reason = this.reason, pool = this.pool;
    const rLit1 = this.rLit1, rLit2 = this.rLit2, toClear = this.toClear;
    toClear.length = 0;
    const out: number[] = [];
    const mark = (v: number) => { if (!seen[v] && level[v]! > 0) { seen[v] = 1; toClear.push(v); } };
    if (impliedLit !== -1) { out.push(impliedLit); mark(impliedLit >>> 1); }
    else if (confl === -2) { mark(this.conflL0 >>> 1); mark(this.conflL1 >>> 1); }
    else if (confl === -3) { mark(this.conflL0 >>> 1); mark(this.conflL1 >>> 1); mark(this.conflL2 >>> 1); }
    else { const len = pool[confl]!; for (let k = confl + 2, end = confl + 2 + len; k < end; k++) mark(pool[k]! >>> 1); }
    for (let i = this.trailTop - 1; i >= this.trailLim[0]!; i--) {
      const lit = this.trail[i]!, v = lit >>> 1;
      if (!seen[v]) continue;
      const r = reason[v]!;
      if (r === -1) out.push(lit ^ 1);
      else if (r === -2) mark(rLit1[v]! >>> 1);
      else if (r === -3) { mark(rLit1[v]! >>> 1); mark(rLit2[v]! >>> 1); }
      else { const len = pool[r]!; for (let k = r + 3, end = r + 2 + len; k < end; k++) mark(pool[k]! >>> 1); }
    }
    for (let i = 0; i < toClear.length; i++) seen[toClear[i]!] = 0;
    return out;
  }

  vivify(maxProps: number): number {
    const startProps = this.propagations, pool = this.pool;
    const cands: number[] = [];
    for (let idx = 0; idx < this.learnts.length; idx++) {
      const off = this.learnts[idx]!, len = pool[off]!;
      if (len > 2 && (pool[off + 1]! >>> 2) <= 6) cands.push(idx);
    }
    cands.sort((ia, ib) => { const a = this.learnts[ia]!, b = this.learnts[ib]!; return (pool[a + 1]! >>> 2) - (pool[b + 1]! >>> 2) || pool[a]! - pool[b]! || ia - ib; });
    let shortened = 0;
    for (let ci = 0; ci < cands.length; ci++) {
      if (this.propagations - startProps >= maxProps) break;
      const idx = cands[ci]!, off = this.learnts[idx]!, origLen = pool[off]!;
      if (origLen <= 2) continue;
      const meta = pool[off + 1]!;
      const lits: number[] = [];
      let satAlready = false;
      for (let k = off + 2, end = off + 2 + origLen; k < end; k++) {
        const l = this.findRep(pool[k]!), lv = this.litVal(l);
        if (lv === 1) { satAlready = true; break; }
        if (lv === UNDEF) lits.push(l);
      }
      if (satAlready) { pool[off] = 0; continue; }
      if (lits.length === 0) { this.unsat = true; return -1; }
      if (lits.length === 1) { pool[off] = 0; if (!this.enqueue(lits[0]!, -1) || this.propagate() !== -1) { this.unsat = true; return -1; } shortened++; continue; }
      lits.sort((a, b) => this.activity[b >>> 1]! - this.activity[a >>> 1]! || a - b);
      let newLits: number[] | null = null;
      const assumed: number[] = [];
      for (let i = 0; i < lits.length; i++) {
        const l = lits[i]!, lv = this.litVal(l);
        if (lv === 1) { newLits = this.collectDecisionSubset(-1, l); break; }
        if (lv === 0) continue;
        assumed.push(l);
        this.trailLim[this.dLevel++] = this.trailTop;
        this.enqueue(l ^ 1, -1);
        const confl = this.propagate(off);
        if (confl !== -1) { newLits = this.collectDecisionSubset(confl, -1); break; }
      }
      this.backtrack(0, false, false);
      const finalLits = newLits ?? assumed;
      if (finalLits.length < origLen) {
        shortened++; pool[off] = 0;
        if (finalLits.length === 0) { this.unsat = true; return -1; }
        if (finalLits.length === 1) { if (!this.enqueue(finalLits[0]!, -1) || this.propagate() !== -1) { this.unsat = true; return -1; } }
        else if (finalLits.length === 2) { this.addDynBin(finalLits[0]!, finalLits[1]!); }
        else {
          this.ensurePool(finalLits.length + 2);
          const noff = this.poolTop;
          this.pool[this.poolTop++] = finalLits.length;
          this.pool[this.poolTop++] = (Math.min(meta >>> 2, finalLits.length) << 2) | 3;
          for (let k = 0; k < finalLits.length; k++) this.pool[this.poolTop++] = finalLits[k]!;
          this.watches[finalLits[0]! ^ 1]!.push(noff, finalLits[1]!);
          this.watches[finalLits[1]! ^ 1]!.push(noff, finalLits[0]!);
          this.learnts[idx] = noff;
        }
      }
    }
    return shortened;
  }

  probeLit(lit: number): number {
    lit = this.findRep(lit);
    if (this.litVal(lit) !== UNDEF) return 0;
    const mark = this.trailTop;
    this.trailLim[this.dLevel++] = mark;
    this.enqueue(lit, -1);
    const c = this.propagate();
    this.backtrack(0, false, false);
    if (c !== -1) {
      if (!this.enqueue(lit ^ 1, -1) || this.propagate() !== -1) { this.unsat = true; return -1; }
      return 1;
    }
    return 0;
  }

  probeVarBoth(v: number): number {
    const p = this.findRep(v << 1);
    if (this.litVal(p) !== UNDEF) return 0;
    const mark = this.trailTop;
    this.trailLim[this.dLevel++] = mark;
    this.enqueue(p, -1);
    if (this.propagate() !== -1) {
      this.backtrack(0, false, false);
      if (!this.enqueue(p ^ 1, -1) || this.propagate() !== -1) { this.unsat = true; return -1; }
      return 1;
    }
    const st = ++this.curPStamp;
    for (let k = mark; k < this.trailTop; k++) { const lit = this.trail[k]!; this.pStamp[lit >>> 1] = st; this.pVal[lit >>> 1] = (lit & 1) ^ 1; }
    this.backtrack(0, false, false);
    this.trailLim[this.dLevel++] = mark;
    this.enqueue(p ^ 1, -1);
    if (this.propagate() !== -1) {
      this.backtrack(0, false, false);
      if (!this.enqueue(p, -1) || this.propagate() !== -1) { this.unsat = true; return -1; }
      return 1;
    }
    const agreed: number[] = [];
    for (let k = mark; k < this.trailTop; k++) { const lit = this.trail[k]!, vv = lit >>> 1; if (this.pStamp[vv] === st && this.pVal[vv] === ((lit & 1) ^ 1)) agreed.push(lit); }
    this.backtrack(0, false, false);
    if (agreed.length > 0) {
      for (let k = 0; k < agreed.length; k++) if (!this.enqueue(agreed[k]!, -1)) { this.unsat = true; return -1; }
      if (this.propagate() !== -1) { this.unsat = true; return -1; }
      return 1;
    }
    return 0;
  }

  shaveDynamic(topVsids: number, maxProps: number): number {
    const startProps = this.propagations, startTrail = this.trailTop;
    if (topVsids > 0) {
      const active: number[] = [];
      for (let v = 0; v < this.nVars; v++) if (this.val[v] === UNDEF && this.repLit[v << 1] === (v << 1) && this.activity[v]! > 0) active.push(v);
      active.sort((a, b) => this.activity[b]! - this.activity[a]! || a - b);
      const lim = Math.min(active.length, topVsids);
      for (let i = 0; i < lim && this.propagations - startProps < (maxProps >>> 2); i++) if (this.probeVarBoth(active[i]!) === -1) return -1;
    }
    const dyn: [number, number, number][] = [];
    for (let b = 0; b < this.blockRanges.length; b++) {
      const [vs, ve] = this.blockRanges[b]!;
      let lo = vs; while (lo < ve && this.litVal(this.findRep(lo << 1)) !== UNDEF) lo++;
      let hi = ve - 1; while (hi >= lo && this.litVal(this.findRep(hi << 1)) !== UNDEF) hi--;
      if (lo <= hi) dyn.push([lo, hi, hi - lo + 1]);
    }
    dyn.sort((a, b) => a[2] - b[2] || a[0] - b[0]);
    for (let pass = 0; pass < 4; pass++) {
      let moved = 0;
      for (let i = 0; i < dyn.length; i++) {
        if (this.propagations - startProps >= maxProps) return this.trailTop - startTrail;
        const e = dyn[i]!; let lo = e[0], hi = e[1];
        while (lo <= hi && this.litVal(this.findRep(lo << 1)) !== UNDEF) lo++;
        while (hi >= lo && this.litVal(this.findRep(hi << 1)) !== UNDEF) hi--;
        if (lo > hi) { e[0] = 1; e[1] = 0; continue; }
        while (lo <= hi) { const r = this.probeLit((lo << 1) | 1); if (r === -1) return -1; if (r === 1) { moved++; while (lo <= hi && this.litVal(this.findRep(lo << 1)) !== UNDEF) lo++; } else break; }
        while (hi >= lo) { const r = this.probeLit(hi << 1); if (r === -1) return -1; if (r === 1) { moved++; while (hi >= lo && this.litVal(this.findRep(hi << 1)) !== UNDEF) hi--; } else break; }
        if (pass === 0 && hi - lo >= 2 && this.propagations - startProps < maxProps) {
          const r = this.probeVarBoth((lo + hi) >>> 1); if (r === -1) return -1; if (r === 1) moved++;
        }
        e[0] = lo; e[1] = hi;
      }
      if (moved === 0) break;
    }
    return this.trailTop - startTrail;
  }

  computeLBD(cStart: number, len: number): number {
    const st = ++this.lbdStamp, lbdMark = this.lbdMark, level = this.level, pool = this.pool;
    let lbd = 0;
    for (let k = cStart, end = cStart + len; k < end; k++) { const lv = level[pool[k]! >>> 1]!; if (lv > 0 && lbdMark[lv] !== st) { lbdMark[lv] = st; lbd++; } }
    return lbd;
  }

  litRedundant(vStart: number, absLevels: number): boolean {
    const stack = this.minStack, seen = this.seen, level = this.level, reason = this.reason, pool = this.pool;
    const rLit1 = this.rLit1, rLit2 = this.rLit2;
    stack.length = 0; stack.push(vStart);
    const topClear = this.toClear.length;
    const check = (rv: number): boolean => {
      if (!seen[rv] && level[rv]! > 0) {
        if (reason[rv] !== -1 && (((1 << (level[rv]! & 31)) & absLevels) !== 0)) { seen[rv] = 1; this.toClear.push(rv); stack.push(rv); }
        else { for (let i = topClear; i < this.toClear.length; i++) seen[this.toClear[i]!] = 0; this.toClear.length = topClear; return false; }
      }
      return true;
    };
    while (stack.length > 0) {
      const v = stack.pop()!, r = reason[v]!;
      if (r === -2) { if (!check(rLit1[v]! >>> 1)) return false; }
      else if (r === -3) { if (!check(rLit1[v]! >>> 1) || !check(rLit2[v]! >>> 1)) return false; }
      else { const len = pool[r]!; for (let k = r + 3, end = r + 2 + len; k < end; k++) if (!check(pool[k]! >>> 1)) return false; }
    }
    return true;
  }

  analyze(confl: number): number {
    const seen = this.seen, level = this.level, pool = this.pool, reason = this.reason;
    const rLit1 = this.rLit1, rLit2 = this.rLit2;
    const learnt = this.learntLits, toClear = this.toClear;
    toClear.length = 0; learnt.length = 1;
    let pathC = 0, p = -1, idx = this.trailTop - 1;
    let extraBump: number[] | null = null;
    const addLit = (q: number) => {
      const v = q >>> 1;
      if (!seen[v] && level[v]! > 0) {
        this.bumpVar(v); seen[v] = 1; toClear.push(v);
        if (level[v] === this.dLevel) {
          pathC++;
          if (reason[v]! >= 0 && (pool[reason[v]! + 1]! & 1)) { if (!extraBump) extraBump = [v]; else extraBump.push(v); }
        } else learnt.push(q);
      }
    };
    do {
      if (confl === -2) { if (p === -1) { addLit(this.conflL0); addLit(this.conflL1); } else addLit(rLit1[p >>> 1]! ^ 1); }
      else if (confl === -3) { if (p === -1) { addLit(this.conflL0); addLit(this.conflL1); addLit(this.conflL2); } else { const pv = p >>> 1; addLit(rLit1[pv]! ^ 1); addLit(rLit2[pv]! ^ 1); } }
      else {
        const meta = pool[confl + 1]!, len = pool[confl]!;
        if (meta & 1) {
          const oldLbd = meta >>> 2;
          if (oldLbd > 2) { const newLbd = this.computeLBD(confl + 2, len); if (newLbd < oldLbd) pool[confl + 1] = (newLbd << 2) | 3; else pool[confl + 1] = meta | 2; }
          else pool[confl + 1] = meta | 2;
        }
        for (let k = confl + 2 + (p === -1 ? 0 : 1), end = confl + 2 + len; k < end; k++) addLit(pool[k]!);
      }
      while (!seen[this.trail[idx]! >>> 1]) idx--;
      p = this.trail[idx--]!; seen[p >>> 1] = 0; pathC--; confl = reason[p >>> 1]!;
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    let absLevels = 0;
    for (let i = 1; i < learnt.length; i++) absLevels |= 1 << (level[learnt[i]! >>> 1]! & 31);
    let out = 1;
    for (let i = 1; i < learnt.length; i++) { const lit = learnt[i]!, v = lit >>> 1; if (reason[v] === -1 || !this.litRedundant(v, absLevels)) learnt[out++] = lit; }
    learnt.length = out;
    for (let i = 0; i < toClear.length; i++) seen[toClear[i]!] = 0;
    const st = ++this.lbdStamp;
    let lbd = 1, btLevel = 0;
    if (out > 1) {
      let maxI = 1; btLevel = level[learnt[1]! >>> 1]!; this.lbdMark[btLevel] = st; lbd++;
      for (let i = 2; i < out; i++) {
        const lv = level[learnt[i]! >>> 1]!;
        if (this.lbdMark[lv] !== st) { this.lbdMark[lv] = st; lbd++; }
        if (lv > btLevel) { btLevel = lv; maxI = i; }
      }
      const tmp = learnt[1]!; learnt[1] = learnt[maxI]!; learnt[maxI] = tmp;
    }
    this.lastLBD = lbd;
    if (extraBump) { for (let i = 0; i < extraBump.length; i++) { const v = extraBump[i]!, r = reason[v]!; if (r >= 0 && ((pool[r + 1]! >>> 2) < lbd)) this.bumpVar(v); } }
    return btLevel;
  }

  reduceDB(): void {
    const pool = this.pool;
    for (let i = 0; i < this.trailTop; i++) { const r = this.reason[this.trail[i]! >>> 1]!; if (r >= 0) pool[r]! |= 0x40000000; }
    const kept: number[] = [], cand: number[] = [];
    for (let i = 0; i < this.learnts.length; i++) {
      const off = this.learnts[i]!, len = pool[off]!;
      if (len === 0) continue;
      const meta = pool[off + 1]!, lbd = meta >>> 2;
      if ((len & 0x40000000) || lbd <= 2) kept.push(off);
      else if (lbd <= 4 && (meta & 2)) { pool[off + 1] = meta & ~2; kept.push(off); }
      else cand.push(off);
    }
    for (let i = 0; i < this.trailTop; i++) { const r = this.reason[this.trail[i]! >>> 1]!; if (r >= 0) pool[r]! &= ~0x40000000; }
    cand.sort((a, b) => (pool[a + 1]! >>> 2) - (pool[b + 1]! >>> 2) || pool[a]! - pool[b]! || a - b);
    const keepN = cand.length >>> 1;
    for (let i = 0; i < keepN; i++) kept.push(cand[i]!);
    for (let i = keepN; i < cand.length; i++) pool[cand[i]!] = 0;
    this.learnts = kept;
  }

  extractLevel0Cells(): Int8Array {
    this.backtrack(0, false, false);
    const out = new Int8Array(this.cellCount).fill(-1);
    for (let i = 0; i < this.cellCount; i++) {
      const rl = this.findRep(i << 1), v = this.val[rl >>> 1]!;
      if (v !== UNDEF) out[i] = v ^ (rl & 1);
    }
    return out;
  }

  reconstructCellVals(): Int8Array {
    const grid = new Int8Array(this.cellCount);
    for (let i = 0; i < this.cellCount; i++) {
      const rl = this.findRep(i << 1), v = this.val[rl >>> 1]!;
      grid[i] = v === UNDEF ? 0 : (v ^ (rl & 1));
    }
    return grid;
  }

  runBudget(addProps: number): boolean {
    if (this.solved) return true;
    if (this.unsat) return false;
    const stopAt = this.propagations + addProps;

    if (!this.initialized) {
      this.initialized = true;
      if (!this.compactStatic()) return false;
      const s0 = this.shaveDynamic(0, Math.min(2_000_000, addProps >>> 2));
      if (s0 === -1) return false;
      const m0 = this.decomposeELS();
      if (m0 === -1) return false;
      if (m0 > 0 || this.trailTop - this.lastCompactLvl0 >= 500) { if (!this.compactStatic()) return false; }
      this.initHeap();
      if (this.heapSize === 0) { this.solved = true; return true; }
    }

    const fastAlpha = 1 / 32, slowAlpha = 1 / 100000, trailAlpha = 1 / 5000;
    while (this.propagations < stopAt) {
      const confl = this.propagate();
      if (confl !== -1) {
        this.conflicts++; this.conflSinceRestart++;
        if (this.dLevel === 0) { this.unsat = true; return false; }
        if (this.trailTop > this.bestTrail) {
          this.bestTrail = this.trailTop;
          for (let i = 0; i < this.trailTop; i++) { const lit = this.trail[i]!; this.targetPhase[lit >>> 1] = (lit & 1) ^ 1; }
        }
        if (!this.useLuby && this.conflicts > 100 && this.trailTop > 1.4 * this.trailAvg) this.conflSinceRestart = 0;
        this.trailAvg = this.conflicts === 1 ? this.trailTop : this.trailAvg + trailAlpha * (this.trailTop - this.trailAvg);
        const btLevel = this.analyze(confl);
        this.backtrack(btLevel);
        const lbd = this.lastLBD;
        this.fastLbd = this.conflicts === 1 ? lbd : this.fastLbd + fastAlpha * (lbd - this.fastLbd);
        this.slowLbd = this.conflicts === 1 ? lbd : this.slowLbd + slowAlpha * (lbd - this.slowLbd);
        const learnt = this.learntLits, len = learnt.length;
        if (len === 1) this.enqueue(learnt[0]!, -1);
        else if (len === 2) { const a = learnt[0]!, b = learnt[1]!; this.addDynBin(a, b); this.enqueue(a, -2, b ^ 1); }
        else {
          this.ensurePool(len + 2);
          const off = this.poolTop;
          this.pool[this.poolTop++] = len; this.pool[this.poolTop++] = (lbd << 2) | 1;
          for (let k = 0; k < len; k++) this.pool[this.poolTop++] = learnt[k]!;
          this.watches[learnt[0]! ^ 1]!.push(off, learnt[1]!); this.watches[learnt[1]! ^ 1]!.push(off, learnt[0]!);
          this.learnts.push(off); this.enqueue(learnt[0]!, off);
        }
        if ((this.conflicts & 2047) === 0 && this.decay < 0.95) this.decay = Math.min(0.95, this.decay + 0.01);
        this.varInc /= this.decay;
      } else {
        if (this.conflicts >= this.nextInproc) {
          this.backtrack(0); this.conflSinceRestart = 0;
          const prevFixed = this.trailTop + this.totalMerged;
          if (this.vivify(800_000) === -1) return false;
          if (this.shaveDynamic(200, this.curShaveBudget) === -1) return false;
          const mg = this.decomposeELS();
          if (mg === -1) return false;
          if (mg > 0 || this.trailTop - this.lastCompactLvl0 >= 800) { if (!this.compactStatic()) return false; }
          this.initHeap();
          if (this.heapSize === 0) { this.solved = true; return true; }
          const gained = (this.trailTop + this.totalMerged) - prevFixed;
          if (gained >= 300) { this.curShaveBudget = 500_000; this.inprocStep = 3000; this.plateau = 0; }
          else {
            this.plateau++;
            this.curShaveBudget = Math.max(250_000, this.curShaveBudget >>> 1);
            this.inprocStep = Math.min(12000, Math.floor(this.inprocStep * 1.4));
            if (this.plateau >= 2) {
              this.useLuby = !this.useLuby;
              if (this.useLuby) { this.lubyIdx = 0; this.nextLuby = 32 * luby(0); }
              this.reseedFrontier(); this.decay = 0.80;
            }
          }
          this.nextInproc = this.conflicts + this.inprocStep;
        }
        let doRestart = false;
        if (this.useLuby) { if (this.conflSinceRestart >= this.nextLuby) { doRestart = true; this.lubyIdx++; this.nextLuby = 32 * luby(this.lubyIdx); } }
        else { if (this.conflSinceRestart >= 50 && this.fastLbd * 0.8 > this.slowLbd) doRestart = true; }
        if (doRestart) {
          this.backtrack(0); this.conflSinceRestart = 0;
          if (this.conflicts >= this.nextRephase) {
            this.rephaseCount++;
            const m = this.rephaseCount % 4;
            if (m === 0 || m === 2) this.phase.set(this.targetPhase);
            else if (m === 1) for (let i = 0; i < this.nVars; i++) this.phase[i]! ^= 1;
            else this.phase.fill(this.rephaseCount & 4 ? 1 : 0);
            this.nextRephase = this.conflicts + 1000 + this.rephaseCount * 350;
            this.bestTrail = this.trailTop;
          }
        }
        if (this.learnts.length >= this.nextReduce) { this.reduceDB(); this.nextReduce = this.learnts.length + 1500; }
        let nextVar = -1;
        while (this.heapSize > 0) { const v = this.heapPop(); if (this.val[v] === UNDEF && this.repLit[v << 1] === (v << 1)) { nextVar = v; break; } }
        if (nextVar === -1) { this.solved = true; return true; }
        this.trailLim[this.dLevel++] = this.trailTop;
        this.enqueue((nextVar << 1) | (this.phase[nextVar]! ^ 1), -1);
      }
    }
    return false;
  }
}

function buildSolver(p: Puzzle, knownOrig: Int8Array | null, stage: number): Solver {
  const W0 = p.width, H0 = p.height;
  const tp: Puzzle = stage === 0 ? p
    : stage === 1 ? { width: W0, height: H0, rows: [...p.rows].reverse().map(r => [...r].reverse()), cols: [...p.cols].reverse().map(c => [...c].reverse()) }
    : { width: H0, height: W0, rows: p.cols, cols: p.rows };
  const W = tp.width, H = tp.height, N = W * H;
  let nextVar = N;
  type LineEnc = { len: number; clues: number[]; lo: number[]; hi: number[]; geBase: number[]; slack: number; cellVar: (c: number) => number; };
  const lines: LineEnc[] = [];
  const blockRanges: [number, number][] = [];
  const prep = (len: number, clues: number[], cellVar: (c: number) => number) => {
    const m = clues.length, lo = new Array<number>(m), hi = new Array<number>(m);
    let pos = 0; for (let j = 0; j < m; j++) { lo[j] = pos; pos += clues[j]! + 1; }
    pos = len; for (let j = m - 1; j >= 0; j--) { pos -= clues[j]!; hi[j] = pos; pos -= 1; }
    const slack = m > 0 ? hi[0]! - lo[0]! : 0;
    const geBase = new Array<number>(m);
    for (let j = 0; j < m; j++) { geBase[j] = nextVar; const cnt = Math.max(0, hi[j]! - lo[j]!); if (cnt > 0) blockRanges.push([nextVar, nextVar + cnt]); nextVar += cnt; }
    lines.push({ len, clues, lo, hi, geBase, slack, cellVar });
  };
  for (let y = 0; y < H; y++) prep(W, tp.rows[y]!, x => y * W + x);
  for (let x = 0; x < W; x++) prep(H, tp.cols[x]!, y => y * W + x);

  const sat = new Solver(nextVar, N, blockRanges);
  if (stage === 1) sat.phase.fill(1);
  if (stage === 2) sat.useLuby = true;
  for (const enc of lines) { const w = 1 / (enc.slack + 1); for (let c = 0; c < enc.len; c++) sat.activity[enc.cellVar(c)]! += w; }

  if (knownOrig) {
    for (let y = 0; y < H0; y++) for (let x = 0; x < W0; x++) {
      const v = knownOrig[y * W0 + x]!;
      if (v === -1) continue;
      const idx = stage === 0 ? y * W0 + x : stage === 1 ? (H0 - 1 - y) * W0 + (W0 - 1 - x) : x * H0 + y;
      sat.addClause([v === 1 ? (idx << 1) : ((idx << 1) | 1)]);
    }
  }

  const POS = (v: number) => v << 1, NEG = (v: number) => (v << 1) | 1;
  const C_TRUE = -1, C_FALSE = -2;
  const getGe = (enc: LineEnc, j: number, s: number) => s <= enc.lo[j]! ? C_TRUE : s > enc.hi[j]! ? C_FALSE : POS(enc.geBase[j]! + (s - enc.lo[j]! - 1));
  const negLit = (l: number) => l === C_TRUE ? C_FALSE : l === C_FALSE ? C_TRUE : (l ^ 1);
  const emit = (a: number, b?: number, c?: number) => {
    if (a === C_TRUE || b === C_TRUE || c === C_TRUE) return;
    const lits: number[] = [];
    if (a !== C_FALSE) lits.push(a);
    if (b !== undefined && b !== C_FALSE) lits.push(b);
    if (c !== undefined && c !== C_FALSE) lits.push(c);
    sat.addClause(lits);
  };
  for (const enc of lines) {
    const { len, clues, lo, hi, cellVar } = enc, m = clues.length;
    if (m === 0) { for (let c = 0; c < len; c++) emit(NEG(cellVar(c))); continue; }
    for (let j = 0; j < m; j++) for (let s = lo[j]! + 2; s <= hi[j]!; s++) emit(negLit(getGe(enc, j, s)), getGe(enc, j, s - 1));
    for (let j = 0; j < m - 1; j++) { const L = clues[j]!; for (let s = lo[j]! + 1; s <= hi[j]!; s++) emit(negLit(getGe(enc, j, s)), getGe(enc, j + 1, s + L + 1)); }
    for (let j = 0; j < m; j++) { const L = clues[j]!; for (let c = lo[j]!, cMax = hi[j]! + L - 1; c <= cMax; c++) emit(negLit(getGe(enc, j, c - L + 1)), getGe(enc, j, c + 1), POS(cellVar(c))); }
    for (let j = 0; j <= m; j++) {
      const prevEndMin = j === 0 ? 0 : lo[j - 1]! + clues[j - 1]!;
      const nextStartMax = j === m ? len : hi[j]!;
      for (let c = prevEndMin; c < nextStartMax; c++) emit(j === 0 ? C_FALSE : getGe(enc, j - 1, c - clues[j - 1]! + 1), j === m ? C_FALSE : negLit(getGe(enc, j, c + 1)), NEG(cellVar(c)));
    }
  }
  return sat;
}

function unmapGrid(p: Puzzle, g: Int8Array, stage: number): Int8Array {
  if (stage === 0) return g;
  const W = p.width, H = p.height, out = new Int8Array(W * H);
  if (stage === 1) {
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) out[y * W + x] = g[(H - 1 - y) * W + (W - 1 - x)]!;
  } else {
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) out[y * W + x] = g[x * H + y]!;
  }
  return out;
}

function mergeKnown(p: Puzzle, dst: Int8Array, srcStage: Int8Array, stage: number): void {
  const W = p.width, H = p.height;
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const v = stage === 0 ? srcStage[y * W + x]! : stage === 1 ? srcStage[(H - 1 - y) * W + (W - 1 - x)]! : srcStage[x * H + y]!;
    if (v !== -1) dst[y * W + x] = v;
  }
}

type Item = {
  id: string; p: Puzzle; area: number;
  stage: number; stageProps: number;
  known: Int8Array; solver: Solver | null; grid: Int8Array | null;
};

function solveAll(I: string, O: string, globalBudget: number): void {
  const ids = readdirSync(I).sort();
  const items: Item[] = ids.map(id => {
    const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    return { id, p, area: p.width * p.height, stage: 0, stageProps: 0, known: new Int8Array(p.width * p.height).fill(-1), solver: null, grid: null };
  });

  const order = [...items].sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0));
  let rem = globalBudget;

  for (const it of order) {
    if (rem <= 0) break;
    const s = buildSolver(it.p, null, 0);
    it.solver = s;
    const slice = Math.min(rem, it.area <= 2800 ? 10_000_000 : 18_000_000);
    const b0 = s.propagations;
    const ok = s.runBudget(slice);
    const used = s.propagations - b0;
    rem -= used; it.stageProps += used;
    if (ok) { it.grid = s.reconstructCellVals(); it.solver = null; }
  }

  const stageCap = [42_000_000, 38_000_000, 100_000_000];
  while (rem > 2_000_000) {
    const pending = order.filter(it => it.grid === null && it.solver !== null && !it.solver.unsat);
    if (pending.length === 0) break;
    pending.sort((a, b) => {
      const sa = a.solver!, sb = b.solver!;
      const fa = (sa.trailTop + sa.totalMerged) / sa.nVars;
      const fb = (sb.trailTop + sb.totalMerged) / sb.nVars;
      return fb !== fa ? fb - fa : (a.id < b.id ? -1 : a.id > b.id ? 1 : 0);
    });
    const per = pending.length === 1 ? rem : Math.min(rem, Math.max(18_000_000, Math.floor(rem / pending.length)));
    for (const it of pending) {
      if (rem <= 0) break;
      let s = it.solver!;
      if (it.stage < 2 && it.stageProps >= stageCap[it.stage]!) {
        mergeKnown(it.p, it.known, s.extractLevel0Cells(), it.stage);
        it.stage++;
        it.stageProps = 0;
        s = buildSolver(it.p, it.known, it.stage);
        it.solver = s;
      }
      const capLeft = stageCap[it.stage]! - it.stageProps;
      const slice = Math.min(rem, pending.length === 1 ? capLeft : Math.min(per, capLeft));
      if (slice <= 0) continue;
      const b0 = s.propagations;
      const ok = s.runBudget(slice);
      const used = s.propagations - b0;
      rem -= used; it.stageProps += used;
      if (ok) { it.grid = unmapGrid(it.p, s.reconstructCellVals(), it.stage); it.solver = null; }
    }
  }

  for (const it of items) {
    const { width: W, height: H } = it.p;
    let grid = it.grid;
    if (!grid) {
      grid = new Int8Array(W * H);
      if (it.solver) {
        mergeKnown(it.p, it.known, it.solver.extractLevel0Cells(), it.stage);
      }
      for (let i = 0; i < W * H; i++) grid[i] = it.known[i] === 1 ? 1 : 0;
    }
    const rows: string[] = [];
    for (let y = 0; y < H; y++) {
      let row = '';
      for (let x = 0; x < W; x++) row += grid[y * W + x] === 1 ? '#' : '.';
      rows.push(row);
    }
    mkdirSync(join(O, it.id), { recursive: true });
    writeFileSync(join(O, it.id, 'solution.txt'), rows.join('\n') + '\n');
  }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
solveAll(I, O, GLOBAL_BUDGET);
