Tests for the paper "Many empty pentagons and hexagons in point sets of small spread"

The formal verification in Lean 4 is in the folder ../lean.  This folder contains numerical tests.
They need Python 3; sym.py also needs the packages sympy and mpmath.
A program stops with an error if a check fails; sym.py prints "ok" or "FAIL" for every constant.

  check_paper.py angle | packing | identities | hereditary | main SEED
           Lemmas 6 and 8, the identities (3), heredity, and Theorems 4, 5 and 9
  chain.py example | random SEED | six SEED
           every step in the proofs of Theorems 4 and 5, averaged exactly over all directions
  holes.py SEED small | six | colour
           Theorems 4, 5 and 9 with a second method for the enumeration of holes, also for coloured sets
  garcia.py SEED N
           the identities (3) and the heredity of the generated holes, also with equal x-coordinates
  garcia_lean.py SEED N
           the identities (3) with the definitions used in ../lean/Spread/Garcia.lean (they are proved in Identities.lean)
  sym.py
           the constants, symbolically
  nine.c
           Every set of 9 points coloured with 2 colours determines a monochromatic triangle without interior
           points: exhaustive search over all signotopes of rank 3 on 9 elements. Every point set in general
           position, sorted by x-coordinate, gives such a signotope. "nine 9 0 1" takes one or two minutes and
           prints "112018190 0 0": their number, then the signotopes and the colourings without such a triangle.
  make_figure.py
           prints the code of Figure 1

All programs were written by the language models named in the Methodology section of the paper.
