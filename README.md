# Empty convex polygons in planar point sets

[中文说明](README.zh.md)

Two mathematical papers, formal proofs of their results in [Lean 4](https://lean-lang.org), and all programs and data.

A *k-hole* of a finite set P of points in the plane, no three on a line, is a set of k points of P in convex position whose
convex hull contains no other point of P.

| Paper | Main results |
|---|---|
| [Planar point sets with fewer empty convex polygons](upper-bounds/paper/kholes.pdf), 22 pages | For all large n there are n points with at most 1.6015 n² 3-holes, 1.8923 n² 4-holes, 0.9801 n² 5-holes, 0.1894 n² 6-holes, all at the same time, and without larger holes. The best constants before were 1.6196, 1.9397, 1.0207 and 0.2006 (Bárány and Valtr, 2004). Every small perturbation of the square grid has at least (1.43 - o(1)) n² 3-holes. |
| [Many empty pentagons and hexagons in point sets of small spread](small-spread/paper/spread.pdf), 12 pages | Let Δ be the ratio of the largest and the smallest distance in a set of n ≥ 30 points. Then the set has at least c n³/Δ² 5-holes and 6-holes. In particular, there are quadratically many if Δ = O(√n). |

## Who has checked this

**No person has.** The papers, the proofs and the programs were written by language models (Claude Opus 5.5 and Claude Opus 5.6 of
Anthropic) in December 2026. The owner of this repository started the project and set its goals, but has not checked the proofs, and nobody
else has reviewed them. The papers have not been submitted to a journal.

What can be relied on is therefore what a computer can check. The formal proofs do not have to be believed: anyone can
run Lean on them, and has to read only the statements and the definitions which occur in them.

## What is verified in Lean

| Result | Lean theorem | Assumptions |
|---|---|---|
| **The four upper bounds** 1.6015, 1.8923, 0.9801, 0.1894 | [`Planar.theorem_1`](upper-bounds/lean/KHoles/Main.lean) | none |
| The same with the exact constants c₃, …, c₆ of the paper | [`Planar.main_theorem`](upper-bounds/lean/KHoles/Main.lean) | none |
| **Lower bound for 5-holes** in sets of spread Δ | [`Spread.theorem_1_pentagons`](small-spread/lean/Spread/Theorem1.lean) | none |
| **Lower bound for 6-holes** in sets of spread Δ | [`Spread.theorem_1`](small-spread/lean/Spread/Theorem1.lean) | every set of 30 points has a 6-hole |
| At least (1+ε) n² 3-holes and (1/2+ε) n² 4-holes in large dense sets | [`Spread.corollary_2b`](small-spread/lean/Spread/Identities.lean) | none |
| Dense sets with O(n²) k-holes and no 7-holes | [`Planar.dense_upper`](upper-bounds/lean/KHoles/Dense.lean) | none |
| All other numbered results of the second paper | see [its table](small-spread/lean/README.md) | see there |
| Harborth's theorem: every set of 10 points has a 5-hole | [`Spread.harborth`](small-spread/lean/Spread/Harborth.lean) | none |
| García's identities for the numbers of 3-holes and 4-holes | [`Spread.garcia₃`, `Spread.garcia₄`](small-spread/lean/Spread/Identities.lean) | none |

"None" means: only the three standard axioms of Lean. The assumption on 30 points is a theorem of
[Heule and Scheucher](https://doi.org/10.1007/978-3-031-57246-3_5), which was formally verified by
[Subercaseaux et al.](https://doi.org/10.4230/LIPIcs.ITP.2024.35)

All these proofs were accepted by the kernel of Lean, starting from an empty environment, and by `nanoda`, an independent proof checker written in Rust.

## What is not verified in Lean

* **Theorem 2 of the first paper**, the lower bound for perturbed grids (1.43). Its proof is computer-assisted. The computations were carried out
  twice, with programs that share no code, and gave identical results; see [upper-bounds/programs](upper-bounds/programs/README.txt).
* **The asymptotic formula** X_k(P_m) = c_k m⁴ + o(m⁴) for the explicit point sets P_m in Theorem 1 of the first paper. The upper bounds do not
  depend on it: the formal proof uses slightly different sets.
* The theorem on 30 points, and the theorems on the existence of monochromatic triangles for three or more colours, which the second paper quotes.
* The sections with remarks at the end of both papers.

The proofs of the first two items were derived again line by line by Claude Opus 5.6, and the statements were tested numerically. No error was
found, but this is weaker than a formal verification. The theorems in the third item are quoted from published papers.

Whether the results are new cannot be checked by a computer either. The literature was searched up to 23 December 2026.

## How to check the formal proofs

Install [elan](https://github.com/leanprover/elan). Then run in `upper-bounds/lean`, and also in `small-spread/lean`:

    lake exe cache get              # downloads the compiled library Mathlib, several GB
    lake build                      # compiles all proofs, a few minutes
    lake env lean Axioms.lean       # prints the axioms on which the theorems depend
    bash recheck.sh                 # checks everything again with two proof checkers

The README files there list all theorems and the definitions which have to be read.

## Folders

| Folder | Content |
|---|---|
| `upper-bounds/paper` | first paper: PDF and LaTeX source |
| `upper-bounds/lean` | its Lean project, 59 files |
| `upper-bounds/programs` | two sets of programs for Theorem 2 and for tests of Theorem 1, with the computed tables |
| `small-spread/paper` | second paper: PDF and LaTeX source |
| `small-spread/lean` | its Lean project, 19 files |
| `small-spread/tests` | numerical tests |
