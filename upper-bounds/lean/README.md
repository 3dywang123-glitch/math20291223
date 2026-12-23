# Lean verification of "Planar point sets with fewer empty convex polygons"

Lean 4.37.1 with Mathlib v4.37.1. There is no `sorry`, and only the three standard axioms of Lean are
used. The code was written by Claude Opus 5.6 (Anthropic). No person has reviewed it.

**The four upper bounds of Theorem 1 are verified completely**, that is, without any assumption:

```lean
/-- for all large `n` there is a set of `n` points in general position with at most `1.6015 n²` empty
triangles, `1.8923 n²` empty quadrilaterals, `0.9801 n²` empty pentagons, `0.1894 n²` empty hexagons
and without empty convex polygons with more vertices. -/
theorem Planar.theorem_1 : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
    GeneralPosition P ∧ P.card = n ∧
      (numHoles 3 P : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧
      (numHoles 4 P : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
      (numHoles 5 P : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧
      (numHoles 6 P : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2 ∧
      ∀ k, 7 ≤ k → numHoles k P = 0
```

`Planar.main_theorem` is the same with `c_k + ε` for every `ε > 0`, where the constants `c_k` are those of formulas (2)
and (3) of the paper. `Planar.h_bounds` states the bounds for the functions `h_k(n)`.

## What has to be read

Lean guarantees the proofs. A reader has to judge whether the statement says what it should say. For Theorem 1 this
means: the theorem above, and the file `Defs.lean`, which contains the definitions of `Plane`, `GeneralPosition`,
`IsHole`, `numHoles` and `h` (about ten lines, in terms of `Collinear`, `ConvexIndependent` and `convexHull` from
Mathlib). None of the other definitions has to be trusted.

## Not verified

* The first sentence of Theorem 1, the asymptotic formula `X_k(P_m) = c_k m⁴ + o(m⁴)` for the explicit sets `P_m`. The formal
  proof uses grids with `K` columns and `L` rows, where `K` is fixed and `L → ∞`, and a signature which is found by averaging.
  So it does not need the equidistribution statement in Lemma 7 and the appendix (Weil's bound for Kloosterman sums).
* Theorem 2. Its proof is computer-assisted. The computations were done twice, with programs that share no code; see
  `../programs`.
* The remarks in Section 10.

## Statements

Names without a prefix are in the namespace `KHoles`. Numbers refer to the paper.

| Paper | Lean | File |
|---|---|---|
| Theorem 1, upper bounds | `Planar.theorem_1`, `Planar.main_theorem`, `Planar.h_bounds` | `Main.lean` |
| (2), (3) | `c3_eq`, `c6_eq`; definitions of `c4`, `c5` | `Final.lean` |
| c₃ < 1.6015, c₄ < 1.8923, c₅ < 0.9801, c₆ < 0.1894 | `constants_lt` | `Final.lean` |
| (20), relations between the constants | `c4_eq`, `c5_eq` | `Euler.lean` |
| Section 2, the perturbed grid | `exists_pert`, `Pert.generalPosition` | `Pert.lean` |
| Lemma 3 | `lead_ne_zero`, `above_or_below` | `Signature.lean` |
| "above" for all sufficiently small δ > 0 | `rAbove_iff` | `Real.lean` |
| Lemma 4 | `openDown_iff`, `above_iff_of_open` | `Open.lean`, `Caps.lean` |
| Corollary 5 | `cap_two`, `cap_three`, `isCap_three_iff`, `no_four`, `blockCaps_sum` | `Open.lean`, `Caps.lean`, `Block.lean` |
| Lemma 6 (holes lie on at most three lines) | `classify`, `cover` | `Classify.lean`, `Normal.lean` |
| Proposition 9 (two lines) | `kappa_eq`, `lim_two`, `lim_codes` | `TwoLine.lean`, `LimTwo.lean`, `Codes.lean` |
| Proposition 10 (three lines) | `lim_three` | `LimLine.lean` |
| Propositions 11-14 (one line) | `hasAvg_G_odd`, `hasAvg_F_odd`, `hasAvg_F_three`, `hasAvg_F_five`, `hasAvg_G_even`, `hasAvg_F_even`, `hasAvg_F_six`, `hasAvg_pow`, `Epow_eq` | `Coeffs.lean`, `AverageF.lean`, `AveragePow.lean` |
| (9), (12) | `agree_line`, `holes_sum`, `card_line_holes` | `Line.lean`, `Hole.lean` |
| (18), the sum over all types of holes | `exists_sig`, `exists_grid` | `Total.lean` |
| No holes with more than six vertices | `no_large_line_holes`, `Planar.main_theorem` | `NoLarge.lean`, `Main.lean` |
| h_k(n) ≤ h_k(n+1) | `Planar.exists_subset` | `Cut.lean` |

The last file, `Dense.lean`, belongs to the companion paper *Many empty pentagons and hexagons in point sets of small
spread*. `Planar.dense_upper` contains the upper bounds of Corollary 2 (a) of that paper, for every α > √(2√3/π).

## Checking

With [elan](https://github.com/leanprover/elan) installed, run in this folder

    lake exe cache get
    lake build
    lake env lean Axioms.lean
    bash leancheck.sh
    bash recheck.sh

`Axioms.lean` lists the axioms on which the theorems depend. `leancheck.sh` passes the modules to the kernel once
more, two at a time; checking all modules at once needs more than 30 GB of memory. `recheck.sh` collects all declarations on
which the theorems depend, including those of Mathlib, and checks them in two ways: with the kernel of Lean, starting
from an empty environment, and with `nanoda`, an independent proof checker written in Rust. Both programs are part of the
Lean toolchain.

Results on 23 December 2026 (59 files, 12,267 lines):

| Check | Result |
|---|---|
| `lake build` | no errors, no `sorry` |
| axioms of the 52 theorems in `Axioms.lean` | only `propext`, `Classical.choice`, `Quot.sound` |
| `leancheck.sh` | accepts all 59 modules |
| kernel of Lean, from an empty environment | accepts the 52 theorems and all 52,140 declarations on which they depend (39,857 theorems) |
| `nanoda` | "Checked 52908 declarations with no errors" |
