# The Lean proof

Lean 4.37.1 with Mathlib v4.37.1 checks both theorems and the corollary of [`PROOF.md`](../PROOF.md). Nothing is assumed: the 60 small lists and the 56 lists of the corollary are checked by Lean's kernel, and so is the result on lattice paths (Lemma 3, whose hooks are those of Kupavskii and Popova, see `PROOF.md`).

The three statements are in [`ThreeGaps.lean`](ThreeGaps.lean):

- `every_three_gaps_tile` (Theorem 1): for all positive p, q, r there is a partition of the integers into sets with gaps p, q, r in some order, and it does not change when everything is moved by 8·max(p, q, r).
- `two_gaps_tile` (Theorem 2): k gaps p and l gaps q, for p and q without a common factor, if q ≥ (k+1)·⌈k/l⌉ or p ≥ (l+1)·⌈l/k⌉.
- `two_gaps_tile_small` (Corollary): k, l ≤ 4 and all positive p, q.

What a person still has to check is that these statements say what we mean. Besides Mathlib's `Setoid.IsPartition` (every integer is in exactly one set, and no set is empty) they use only two short definitions at the start of `ThreeGaps/Basic.lean`: `points` and `HasGaps`.

## Run it

Install [Lean](https://lean-lang.org/), open a terminal in this folder and run

    lake exe cache get
    lake build

The first command downloads several GB. Lean prints many warnings about style and imports, which are harmless. `lake build` also prints what the theorems rely on, between the warnings. To see only these lines, run it again and filter the output, with `lake build | grep "depends on axioms"`, or in PowerShell with `lake build | Select-String "depends on axioms"`. They should list only Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.

| File | Content | In `PROOF.md` |
|---|---|---|
| `ThreeGaps/Basic.lean` | definitions, putting tilings together, common factors | Section 1 |
| `ThreeGaps/Columns.lean` | the patterns, and the cases r = p + q, q = r and p = q | Lemma 1, Section 5 |
| `ThreeGaps/MainCase.lean` | blocks and the main case | Lemma 2, Section 4 |
| `ThreeGaps/Small.lean` | the 60 small lists | Section 5 |
| `ThreeGaps/TwoLengths.lean` | two different gaps, the 56 lists | Section 6 |
| `ThreeGaps/Imports.lean` | the parts of Mathlib that are used | |
