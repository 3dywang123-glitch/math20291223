# Lean verification of "Many empty pentagons and hexagons in point sets of small spread"

Lean 4.37.1 with Mathlib v4.37.1. There is no `sorry`, and only the three standard axioms of Lean are used.
The code was written by Claude Opus 5.6 (Anthropic). No person has reviewed it.

All lemmas, theorems, propositions and corollaries of the paper are verified. Two results which the paper quotes from
the literature are proved here as well: Harborth's theorem that every set of 10 points in general position has a
5-hole, and García's identities, formula (3) of the paper. Therefore the results on 5-holes, Corollary 2 (b) and
Theorem 3 for two colours do not depend on any assumption. The other existence theorems which the paper quotes are explicit
hypotheses; see the last column of the table.

The upper bounds in Corollary 2 (a) use the construction of the companion paper *Planar point sets with fewer empty convex
polygons*. They are proved in the Lean project of that paper (`../../upper-bounds/lean`), as `Planar.dense_upper` in `KHoles/Dense.lean`.

## Statements

All names are in the namespace `Spread`.

| Paper | Lean | File | Hypotheses |
|---|---|---|---|
| Theorem 1, 5-holes | `theorem_1_pentagons` | `Theorem1.lean` | none |
| Theorem 1, both parts | `theorem_1` | `Theorem1.lean` | `heule_scheucher` |
| Corollary 2 (a), lower bound for k = 5 | `dense_sets_pentagons` | `Theorem1.lean` | none |
| Corollary 2 (a), lower bounds for k = 5, 6 | `dense_sets` | `Theorem1.lean` | `heule_scheucher` |
| Corollary 2 (a), lower bounds for k = 3, 4 | follow from `corollary_2b` | `Identities.lean` | none |
| Corollary 2 (b) | `corollary_2b` | `Identities.lean` | none |
| Theorem 3, two colours, with g = 10 | `theorem_3_two_colours` | `Theorem1.lean` | none |
| Theorem 3 | `theorem_3` | `Theorem1.lean` | `hex` |
| Theorems 4 and 5 | `theorem_4`, `theorem_5` | `Main.lean` | none |
| Lemma 6 | `lemma_6` | `Angle.lean` | none |
| Lemma 7 | `lemma_7` | `Strips.lean` | none |
| Lemma 8 | `lemma_8` | `Packing.lean` | none |
| Theorem 9 | `theorem_9` | `SmallSpread.lean` | none |
| Statement about large holes after Theorem 9 | `theorem_9_long` | `SmallSpread.lean` | none |
| Remark after Theorem 9 | `card_ge_div_spread` | `SmallSpread.lean` | none |
| Corollary 10 | `corollary_10` | `Further.lean` | the assumption of the corollary |
| Propositions 11 and 13 | `proposition_11`, `proposition_13` | `Further.lean` | none |
| Proposition 12 | `proposition_12` | `Random.lean` | none |
| Harborth's theorem | `harborth` | `Harborth.lean` | none |
| García's identities (3) | `garcia₃`, `garcia₄` | `Identities.lean` | none |

The hypotheses are

* `heule_scheucher`: every set of 30 points in general position has a 6-hole (Heule and Scheucher
  2024; formally verified by Subercaseaux et al., ITP 2024);
* `hex`: every set of `g` points determines a monochromatic triangle with at most `s` interior points
  (for three colours Basu et al. 2016, for more Cravioto-Lagos et al. 2019).

The remarks in Section 6 of the paper are not formalized.

## What has to be read

Lean guarantees the proofs. A reader has to judge whether the definitions and the statements say what
the paper says. The definitions are

* `Defs.lean`: points, general position, spread, holes, hereditary patterns, type, energy;
* `monochromatic` in `Examples.lean` (Theorem 3) and `polygons` in `Further.lean` (Corollary 10);
* `Before` in `Slopes.lean` and `IsCorner`, `generated₃`, `generated₄` and `numVertices` in `Garcia.lean` (the identities (3));
* `proj` in `Angle.lean` (Lemma 6) and `strip` in `Strips.lean` (Lemma 7).

Differences between the formal statements and the text:

* Coloured point sets are point sets in a coloured plane: a colouring is a function `χ : Plane → C`.
* A random direction is `u = (cos φ, sin φ)` with `φ` uniformly distributed in `[0, 2π]`. In the proofs of
  the theorems only `[0, π]` is used, because `u` and `-u` give the same projections.
* In Corollary 10 the interior of a polygon with vertex set `T` can be any set `A` with `R T A`. The only
  property which is used is that `A` is contained in the convex hull of `T`.
* In Proposition 12 the expectation is a lower integral `∫⁻`, so that nothing has to be assumed about
  measurability, and the pattern may depend on the random points.
* For two colours the paper uses g = 9 from the literature; `theorem_3_two_colours` has g = 10, which follows from
  Harborth's theorem.

The proofs follow the paper. Lemma 8 uses an elementary inequality instead of the subharmonicity of
`1/|x|`, and in Theorem 9 the points are not rescaled.

## The proof of Harborth's theorem

Let `Q` be a set of 10 points in general position without a 5-hole. Take the lowest of the leftmost points as number 0 and sort the
others around it. The orientations of the triples and the relation "p lies in the triangle a b c" satisfy 1395 clauses
(`HarborthClauses.lean`). A SAT solver has found a proof that these clauses contradict each other: a sequence of 631 clauses,
each of which follows from earlier ones by unit propagation. `HarborthData.lean` contains this proof. `Resolution.lean` contains
a checker, the proof that the checker is correct, and `Harborth.lean` lets the kernel of Lean run it (`decide +kernel`;
no compiled code is trusted). The script `harborth_data.py` generates the data again:

    python harborth_data.py path/to/cadical

## How to check

Install [elan](https://github.com/leanprover/elan) and run in this folder

    lake exe cache get
    lake build
    lake env lean Axioms.lean
    bash leancheck.sh
    bash recheck.sh

`Axioms.lean` prints the axioms on which the theorems depend. These are the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`. `leancheck.sh` passes every module to the kernel once more. `recheck.sh` collects
all declarations on which the theorems depend, including those of Mathlib, and checks them in two ways: with the kernel of
Lean, starting from an empty environment, and with `nanoda`, an independent proof checker written in Rust. Both
programs are part of the Lean toolchain.

Results on 23 December 2026 (19 files, 6,197 lines):

| Check | Result |
|---|---|
| `lake build` | no errors, no `sorry` |
| axioms of the 25 theorems in `Axioms.lean` | only `propext`, `Classical.choice`, `Quot.sound` |
| `leancheck.sh` | accepts all 19 modules |
| kernel of Lean, from an empty environment | accepts the 25 theorems and all 48,274 declarations on which they depend (36,400 theorems) |
| `nanoda` | "Checked 49038 declarations with no errors" |
