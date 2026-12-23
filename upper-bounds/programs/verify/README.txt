Second set of programs for the paper "Planar point sets with fewer empty convex polygons".

They were written by a large language model in December 2026, after the first set of programs (in the folder above) and without using
its code.  Numbers of theorems, sections and equations refer to the paper.  The C++ programs need C++17, for instance

  g++ -O2 -std=c++17 -pthread words.cpp -o words                 cl /O2 /EHsc /std:c++17 words.cpp
  g++ -O2 -std=c++17 -fopenmp -mavx2 count.cpp -o count          cl /O2 /openmp /arch:AVX2 /EHsc /std:c++17 count.cpp

(only Visual Studio 2022 was tested).  The Python programs need Python 3 and, where indicated, numpy, sympy and mpmath.
A check that fails stops the program with an error message or prints it.  The times are for a computer with 16 threads.

Theorem 1

  sets.py M SEED KIND            all holes of P_m from the definition with exact integers; types of the holes (Lemma 6);
                                 the relations (20).    "sets.py 9 0 F" takes seconds
  lattice_lemma.py               Lemma 6 for all sets of 3, 4 or 5 points in a 5 x 5 grid; a second
  equidistribution 1 480         Lemma 7: the counts for m = 480 and their residues modulo 4; seconds
  oneline TMIN TMAX SEED MODE    the averages E_t of Section 7 by brute force:
                                   oneline 2 11 3 0 > a.txt      all subsets of a line, random signs (seed 3)
                                   oneline 2 40 5 1 > b.txt      dynamic programming
  oneline_compare.py a.txt b.txt compares them with Propositions 11-14
  constants.py                   the constants in Sections 1, 6, 8, 9 and 10, symbolically and numerically
  count M F|H [SEED]             the numbers of k-holes in Table 3; "count 128 F" takes a second, 256 ten seconds, 512 five minutes.
                                 F: P_m, H: Horton's perturbation.  Results: tables/count.txt

Theorem 2

  inequality.py M SEED KIND      inequality (21) and X_5 >= X_3 - n^2 for small perturbations; seconds for M = 7
  equidistribution 2 200         Lemma 15 for four test functions; seconds
  words N                        all signotopes on N elements; N = 9 takes seconds.  Results: tables/words_N*.txt
  windows W N0 N1                the dynamic programme for the bound (c); two minutes and 2 GB of memory for W = 9.
                                 Results: tables/windows_8.txt (N = 10,...,40), tables/windows_9.txt (N = 10,...,20)
  compare.py                     compares these tables with those of the first programs in ../runs/sig
  integral.py [no9]              the integral in the proof of Theorem 2 by numerical integration
  table2.py                      Table 2 and the statements below it
