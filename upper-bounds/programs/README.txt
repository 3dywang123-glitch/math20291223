Programs for the paper "Planar point sets with fewer empty convex polygons"

The programs were written by the language models named in the Methodology section of the paper, in two rounds.  This folder contains
the first set (Claude Opus 5.5).  The folder verify/ contains the second set (Claude Opus 5.6), which does not use the code of the
first one; see verify/README.txt.  The folder ../lean contains a
complete formal proof of the four upper bounds of Theorem 1 in Lean 4.  Numbers of theorems, sections and equations refer to the paper.

Run the programs in this folder.  Compile the C programs for instance with

  gcc -O2 -fopenmp -mavx2 windp.c -o windp -lm            cl /O2 /openmp /arch:AVX2 windp.c

(only Visual Studio 2022 was tested; kh.c and optk.c must be compiled without -ffast-math).  The Python programs need Python 3,
paper_check.py also mpmath, twoline_formula.py also sympy.  The times are for a computer with 16 threads.

Computer-assisted part of the proof of Theorem 2

  signotope N [PART PARTS]     all signotopes on N elements; prints their number and the minimal triples (T,A,B).
                               N = 9 takes about two minutes.              Results: runs/sig/N*.txt
  windp W N0 N1                the dynamic programme for the bound (c).    Results: runs/sig/dp8.txt (N = 10,...,40)
                               W = 9 takes several minutes.                         runs/sig/dp9.txt (N = 10,...,20)
  barrier.py                   the integral in exact rational arithmetic from these tables, and Table 2; one second
  dpcheck N SEED ITERATIONS    heuristic search for configurations with a small value of T + N(A+B).
                               Results (N, smallest value, T, A+B): runs/sig/h_*.txt

Tests for Theorem 1

  paper_check.py               the constants directly from Propositions 9-14 with 40 digits, compared with (2) and (3);
                               the constants of Barany and Valtr; Lemma 15 for the new sets; seconds
  twoline_formula.py           the constants of Proposition 9
  verify_lemmas.py             Lemma 4, Corollary 5 and Propositions 11-14 for random signs; seconds.  Lines marked BAD
                               should occur only for t = 3, 5, 6, the exceptional cases of Propositions 12 and 13
  checkprop TMAX SEED [horton] Propositions 11-14 for one fixed signature; "checkprop 40 1" takes seconds, TMAX <= 74
  kh struct M SEED merge 2 2 plus          numbers of holes of P_M (Table 3);  "horton plus" instead of "merge 2 2 plus"
                               gives Horton's perturbation, "brute" instead of "struct" a slow general method for small M.
                               Results: runs/plus/*.txt

Other perturbations (Section 10)

  optk eval|anneal DIM N T ... numbers of k-holes for periodic perturbations with period N, and optimization of the heights
  opt  eval|anneal DIM N T ... the same for triangles.  DIM 0: all lines carry functions of one type; DIM 1: the heights
                               depend on x modulo N; DIM 2: on x and y modulo N.  Results: runs/opt/*.txt
  thin, thin2 M DESIGN SEED    effect of removing and adding points on X_3/n^2
