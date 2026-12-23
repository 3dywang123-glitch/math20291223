import Lax219221.Averages

/-!
---
title: The averages for powers of two
type: proposition
---
For $\mu\ge0$ let
$$B_\mu(q)=1+2^\mu q+(2^{\mu+1}-\mu-2)q^2+(2^\mu-\mu-1)q^3.$$
For $s\ge1$ we have
$$E_{2^s}^H=(1+q)\Bigl(2^{1-s}+\sum_{\mu=1}^{s-1}2^{-\mu}B_\mu(q)\Bigr).$$
For the types $F$ and $F'$ the same formula holds if $B_\mu$ is replaced by $B_{\mu-1}$ for all $\mu$ with
$2\le\mu\le s-1$ and $\mu\equiv s-1\pmod2$ (type $F$) or $\mu\equiv s\pmod2$ (type $F'$).
-/

namespace Lax219221.PowersOfTwo

open Lax219221.Signatures Lax219221.Averages Finset Polynomial

/-- The polynomial `B_μ(q)`. Its coefficients are the numbers of open-down caps with `0`, `1`, `2` and
`3` elements in an interval of `2^μ` consecutive integers. -/
noncomputable def B (μ : ℕ) : ℚ[X] :=
  1 + C ((2 : ℚ) ^ μ) * X + C ((2 : ℚ) ^ (μ + 1) - μ - 2) * X ^ 2 +
    C ((2 : ℚ) ^ μ - μ - 1) * X ^ 3

/-- The polynomial `B_μ` or `B_{μ-1}` which occurs in the formula for `t = 2^s` and the type `K`. -/
noncomputable def Bmod (K : Kind) (s μ : ℕ) : ℚ[X] :=
  if 2 ≤ μ ∧ ((K = .F ∧ μ % 2 = (s - 1) % 2) ∨ (K = .G ∧ μ % 2 = s % 2)) then B (μ - 1) else B μ

/-- The average for `t = 2^s`. -/
axiom hasAvg_pow (K : Kind) {s : ℕ} (hs : 1 ≤ s) :
    HasAvg K (2 ^ s) ((1 + X) * (C ((1 / 2) ^ (s - 1)) +
      ∑ μ ∈ Ico 1 s, C ((1 / 2) ^ μ) * Bmod K s μ))

end Lax219221.PowersOfTwo
