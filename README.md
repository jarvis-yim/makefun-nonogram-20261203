# Nonogram Solver

Entry for the make.fun bounty **Build the best nonogram solver**
(`nonogram-solver-01-run-20261202`): one program answers a whole set of
10 nonogram puzzles in a single run.

## How it works

`main.ts` (Node 22, no dependencies) reads `/input/<id>/puzzle.txt` for
each instance and writes `/output/<id>/solution.txt`:

1. **Exact line solving** — forward/backward feasibility tables over
   every placement of a line's blocks, forcing every cell all placements
   agree on. Propagation runs to a fixed point, re-solving only dirty
   lines.
2. **Probing** — each unknown cell is tried both ways (propagating from
   that cell's row and column only); a value that contradicts is ruled
   out, and cells both trials agree on are set.
3. **Depth-first search with lookahead branching** — the branch cell is
   the first unknown cell of the row or column with the fewest unknown
   cells; both values are tried with propagation first, so a contradicting
   value forces the other and the search recurses into the trial that
   determined more cells first.

The search is budgeted by counted work (line solves), never by the wall
clock, so two runs write identical bytes. Every instance gets a
valid-format answer even when the search budget runs out (unknown cells
written as `.`).

## Local run

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

On the kit's practice set this solves 6 of 10 instances (all four small
ones and both mid-size ones) in about 12 seconds on one CPU.

## License

MIT — see `LICENSE`.
