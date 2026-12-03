// Nonogram solver: exact line DP + propagation to a fixed point +
// placement-branching depth-first search. Pure JavaScript, Node 22, no
// dependencies. Deterministic: the search is budgeted by counted work
// (line solves), never by the wall clock, so two runs write identical
// bytes.
//
// Usage: node main.ts, reading /input/<id>/puzzle.txt (or
// MAKEFUN_INPUT_DIR) and writing /output/<id>/solution.txt (or
// MAKEFUN_OUTPUT_DIR). Every instance gets a valid-format answer even
// when the search budget runs out (unknown cells written as '.').
//
// Cell values: 0 unknown, 1 filled, 2 empty.
// Line-solve scratch is reused across calls (never re-entrant) so the
// hot loop allocates nothing.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budget, counted in line solves. Shared across the whole set so a
// hard puzzle cannot eat the wall the other nine need; per-puzzle caps
// below keep one instance from taking it all.
const GLOBAL_WORK_BUDGET = 700000;
const DEBUG = process.env.MAKEFUN_DEBUG === '1';

// Scratch buffers, sized for the largest line the competition draws
// (70 cells, at most ~36 blocks). Reused by every line solve.
const MAXL = 128;
const SCR = {
  preF: new Int32Array(MAXL + 1),
  preE: new Int32Array(MAXL + 1),
  fwd: new Uint8Array((MAXL + 1) * (MAXL + 1)),
  bwd: new Uint8Array((MAXL + 1) * (MAXL + 1)),
  fill: new Int32Array(MAXL + 1),
  rowBuf: new Int8Array(MAXL),
  rowOut: new Int8Array(MAXL),
  colBuf: new Int8Array(MAXL),
  colOut: new Int8Array(MAXL),
};

// ---------------------------------------------------------------- puzzle

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(puz, grid) {
  const out = [];
  for (let y = 0; y < puz.height; y++) {
    let row = '';
    for (let x = 0; x < puz.width; x++) row += grid[y * puz.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(puz, grid) {
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < puz.height; y++) {
    if (!same(lineClue(grid.subarray(y * puz.width, (y + 1) * puz.width)), puz.rows[y])) return false;
  }
  for (let x = 0; x < puz.width; x++) {
    const col = [];
    for (let y = 0; y < puz.height; y++) col.push(grid[y * puz.width + x]);
    if (!same(lineClue(col), puz.cols[x])) return false;
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// ------------------------------------------------------------- line solver
//
// solveLine(line, clue, out): the exact line solve. Every placement of
// the blocks consistent with the known cells is considered (forward /
// backward feasibility tables); a cell is forced filled when every
// placement fills it, forced empty when every placement leaves it empty.
// Returns false on contradiction. `out` receives the solved line
// (UNKNOWN where undecided). `line`/`out` are views into scratch or the
// grid; only the first L cells are touched.

function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const { preF, preE, fwd, bwd, fill } = SCR;
  preF[0] = 0;
  preE[0] = 0;
  for (let i = 0; i < L; i++) {
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => preF[b] - preF[a] === 0;
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;

  const W = L + 1;
  // fwd[j*W+i]: blocks 0..j-1 fit inside line[0..i).
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  // fwd[j*W+0] is never written by the recurrence below (an empty prefix
  // holds no block); zero it explicitly, the scratch is reused.
  for (let j = 1; j <= k; j++) fwd[j * W] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) { if (fwd[s] === 1) ok = 1; }
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * W + L] !== 1) return false;

  // bwd[j*W+i]: blocks j..k-1 fit inside line[i..L).
  for (let i = 0; i <= L; i++) bwd[k * W + i] = noFilled(i, L) ? 1 : 0;
  // bwd[j*W+L] is never written by the recurrence below (an empty suffix
  // holds no block); zero it explicitly, the scratch is reused.
  for (let j = 0; j < k; j++) bwd[j * W + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      else {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) { if (bwd[k * W + e] === 1) ok = 1; }
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }

  // Every feasible placement of every block, marked with a difference array.
  for (let i = 0; i <= L; i++) fill[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      let left;
      if (j === 0) left = fwd[s] === 1;
      else left = s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = bwd[k * W + e] === 1;
      else right = e < L && line[e] !== FILLED && bwd[(j + 1) * W + e + 1] === 1;
      if (!right) continue;
      fill[s]++;
      fill[e]--;
    }
  }

  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fill[c];
    const canFill = run > 0;
    let canEmpty = false;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) { canEmpty = true; break; }
    }
    if (line[c] === FILLED) {
      if (!canFill) return false;
      out[c] = FILLED;
    } else if (line[c] === EMPTY) {
      if (!canEmpty) return false;
      out[c] = EMPTY;
    } else if (canFill && canEmpty) out[c] = UNKNOWN;
    else if (canFill) out[c] = FILLED;
    else if (canEmpty) out[c] = EMPTY;
    else return false;
  }
  return true;
}

// ------------------------------------------------------------ propagation
//
// propagate(puz, grid, ctx, rowDirty, colDirty): line solving to a fixed
// point, re-solving only dirty lines. Returns 'solved' | 'stuck' |
// 'contradiction' | 'budget'. `ctx` is {work, budget}: each line solve
// counts 1 unit of work. A dirty line with no unknown cell is verified
// against its clue directly instead of re-solved.

function propagate(puz, grid, ctx, rowDirty, colDirty) {
  const { width: W, height: H, rows, cols } = puz;
  const rowBuf = SCR.rowBuf;
  const rowOut = SCR.rowOut;
  const colBuf = SCR.colBuf;
  const colOut = SCR.colOut;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        const got = lineClue(rowBuf.subarray(0, W));
        const want = rows[y];
        if (got.length !== want.length || got.some((v, i) => v !== want[i])) return 'contradiction';
        continue;
      }
      if (++ctx.work > ctx.budget) return 'budget';
      if (!solveLine(rowBuf.subarray(0, W), rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        const got = lineClue(colBuf.subarray(0, H));
        const want = cols[x];
        if (got.length !== want.length || got.some((v, i) => v !== want[i])) return 'contradiction';
        continue;
      }
      if (++ctx.work > ctx.budget) return 'budget';
      if (!solveLine(colBuf.subarray(0, H), cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puz, grid) ? 'solved' : 'contradiction';
}

// ---------------------------------------------------------------- probing
//
// probe(puz, grid, ctx): grid is at a fixed point. One pass over the
// unknown cells, in row-major order: try each cell both ways (each trial
// propagates from that cell's row/col only). A value that contradicts is
// ruled out (the other trial's grid, already propagated, is kept); cells
// both trials agree on are set, then propagated. Passes repeat while a
// pass moves anything. Mutates grid. Returns 'solved' | 'stuck' |
// 'contradiction' | 'budget'.

function probe(puz, grid, ctx) {
  const { width: W, height: H } = puz;
  for (;;) {
    const cells = [];
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) cells.push(i);
    if (cells.length === 0) return verify(puz, grid) ? 'solved' : 'contradiction';
    let moved = false;
    for (const cell of cells) {
      if (grid[cell] !== UNKNOWN) continue;
      if (ctx.work >= ctx.budget) return 'budget';
      const y = (cell / W) | 0;
      const x = cell % W;
      const trial = (value) => {
        const g = grid.slice();
        g[cell] = value;
        const rd = new Uint8Array(H);
        const cd = new Uint8Array(W);
        rd[y] = 1;
        cd[x] = 1;
        return { grid: g, status: propagate(puz, g, ctx, rd, cd) };
      };
      const a = trial(FILLED);
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      if (ctx.work >= ctx.budget) return 'budget';
      const b = trial(EMPTY);
      if (b.status === 'solved') { grid.set(b.grid); return 'solved'; }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction') { grid.set(b.grid); moved = true; }
      else if (b.status === 'contradiction') { grid.set(a.grid); moved = true; }
      else {
        // Cells both trials agree on are forced; propagate from them.
        const rd = new Uint8Array(H);
        const cd = new Uint8Array(W);
        let any = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            rd[(i / W) | 0] = 1;
            cd[i % W] = 1;
            any = true;
          }
        }
        if (any) {
          const st = propagate(puz, grid, ctx, rd, cd);
          if (st !== 'stuck') return st;
          moved = true;
        }
      }
    }
    if (!moved) return 'stuck';
    if (ctx.work >= ctx.budget) return 'budget';
  }
}

// ------------------------------------------------------------------- search
//
// Depth-first search with lookahead branching. The branch cell is the
// first unknown cell of the row or column with the fewest unknown cells.
// Both values are tried with propagation first: a value that contradicts
// forces the other, a value that solves ends the search, otherwise the
// search recurses into the trial that determined more cells first.
// Returns a solved grid, or null.

function pickBranchCell(puz, grid) {
  const { width: W, height: H } = puz;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  return best;
}

function dfs(puz, grid, ctx) {
  if (ctx.work >= ctx.budget) return null;
  const cell = pickBranchCell(puz, grid);
  if (cell < 0) return null;
  const { width: W, height: H } = puz;
  const y = (cell / W) | 0;
  const x = cell % W;
  const trials = [];
  for (const value of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = value;
    const rd = new Uint8Array(H);
    const cd = new Uint8Array(W);
    rd[y] = 1;
    cd[x] = 1;
    const st = propagate(puz, g, ctx, rd, cd);
    if (st === 'solved') return g;
    trials.push({ grid: g, status: st });
    if (ctx.work >= ctx.budget) return null;
  }
  const [a, b] = trials;
  if (a.status === 'contradiction' && b.status === 'contradiction') return null;
  if (a.status === 'contradiction') return dfs(puz, b.grid, ctx);
  if (b.status === 'contradiction') return dfs(puz, a.grid, ctx);
  // Both stuck: recurse into the trial that determined more cells first.
  const order = countUnknown(a.grid) <= countUnknown(b.grid) ? [a, b] : [b, a];
  for (const t of order) {
    const solved = dfs(puz, t.grid, ctx);
    if (solved) return solved;
    if (ctx.work >= ctx.budget) return null;
  }
  return null;
}

// ------------------------------------------------------------- per instance

function solveOne(puz, ctx) {
  const grid = new Int8Array(puz.width * puz.height);
  const rd = new Uint8Array(puz.height).fill(1);
  const cd = new Uint8Array(puz.width).fill(1);
  let st = propagate(puz, grid, ctx, rd, cd);
  if (st === 'solved') return { grid, solved: true };
  if (st === 'stuck') {
    // Probing gets its own slice of the puzzle's budget; the search
    // keeps the rest. Big puzzles resist probing, so theirs is smaller.
    const probeCap = puz.width * puz.height <= 2000 ? 120000 : 40000;
    const savedBudget = ctx.budget;
    ctx.budget = Math.min(ctx.budget, ctx.work + probeCap);
    st = probe(puz, grid, ctx);
    ctx.budget = savedBudget;
    if (st === 'solved') return { grid, solved: true };
  }
  if (st === 'stuck' || st === 'budget') {
    const solved = dfs(puz, grid, ctx);
    if (solved) return { grid: solved, solved: true };
  }
  return { grid, solved: false };
}

// --------------------------------------------------------------------- main

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const puzzles = ids.map((id) => ({
    id,
    puz: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
  }));
  // Smallest first, so a hard puzzle cannot starve the easy ones.
  puzzles.sort((a, b) => (a.puz.width * a.puz.height) - (b.puz.width * b.puz.height));

  const ctx = { work: 0, budget: GLOBAL_WORK_BUDGET };
  const results = new Map();
  for (const { id, puz } of puzzles) {
    // Per-puzzle cap: larger puzzles get more work, but never more than
    // what is left of the global budget.
    const cells = puz.width * puz.height;
    const remaining = ctx.budget - ctx.work;
    if (remaining <= 0) {
      results.set(id, { puz, grid: new Int8Array(cells), solved: false });
      continue;
    }
    // Big puzzles resist both probing and search, so their cap is flat;
    // smaller ones get room proportional to their size.
    const cap = cells <= 2000
      ? Math.min(remaining, 40000 + 80 * cells)
      : Math.min(remaining, 100000);
    const startWork = ctx.work;
    const savedBudget = ctx.budget;
    ctx.budget = startWork + cap;
    const { grid, solved } = solveOne(puz, ctx);
    ctx.budget = savedBudget;
    results.set(id, { puz, grid, solved });
    if (DEBUG) {
      console.error(`${id} ${puz.width}x${puz.height} solved=${solved} ` +
        `unknown=${countUnknown(grid)} work=${ctx.work - startWork} totalWork=${ctx.work}`);
    }
  }

  for (const { id } of puzzles) {
    const { puz, grid } = results.get(id);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(puz, grid));
  }
  if (DEBUG) console.error(`total work=${ctx.work} budget=${GLOBAL_WORK_BUDGET}`);
}

main();
