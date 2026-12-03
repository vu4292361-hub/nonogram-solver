# Nonogram solver

A nonogram (paint-by-numbers) solver in a single `main.ts`, Node 22,
erasable TypeScript only, node builtins only, no network, no clock,
fully deterministic.

## Method

1. **DP line solving** — for each row and column, forward/backward dynamic
   programming over the block clues computes every placement consistent
   with the known cells; cells forced by every placement are fixed.
   Repeated to a fixed point over rows and columns.
2. **Full probing** — every unknown cell is tried both ways (filled and
   empty) with dirty-line propagation only. A value that contradicts
   proves the other (the surviving trial's whole grid is adopted), and
   cells both trials agree on are fixed. Repeats until a full pass
   moves nothing.
3. **Backtracking search** — branches on the first unknown cell of the
   shortest line (fewest unknowns), filled first, with dirty-line
   propagation after each guess.

Work is budgeted by line solves, scaled by puzzle size, never by the
wall clock, so two runs write identical bytes. The 60-70-cell puzzles
get a small probing budget only, so a hard set cannot eat the whole
60-second wall for the set.

## Practice result

`grade-local` on the kit's practice set: score **600,000 / 1,000,000**
(6 of 10 puzzles solved, all 10 answered in format), slowest execution
8.2s of the 60s wall budget. The house baseline (line-guess 1.0.0)
scores 200,000 on the same set.

## Files

- `main.ts` — the solver (reads `/input/<id>/puzzle.txt`, writes
  `/output/<id>/solution.txt`)
- `LICENSE` — MIT (starter licence)
