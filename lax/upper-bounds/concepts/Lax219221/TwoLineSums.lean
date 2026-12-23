import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
---
title: The sums for the holes on two lines
type: proposition
---
For integers $s,s'\ge0$, not both $0$, let
$$\omega(s,s')=\frac{3\max(s,s')-\min(s,s')}{\max(s,s')^2}.$$
For $m\to\infty$ the number of triples $(P,v,u)$ with $v=(a,b)$, $a\ge1$, $\det(v,u)=1$ for which
$P$, $P+sv$, $P+u$, $P+u+s'v$ belong to the $m\times m$ grid is $(3/\pi^2)\,\omega(s,s')m^4+o(m^4)$. An open-up cup or an
open-down cap with $r$ elements has the span $0$ if $r=1$, the span $2^e$ with $e\ge0$ if $r=2$, and the span $2^e$ with
$e\ge1$ if $r=3$, and it starts at a given point with probability $1$ and $2^{-e}$, respectively. This leads to the sums
$$\Sigma_{1,2}=\sum_{e\ge0}2^{-e}\omega(0,2^e),\quad \Sigma_{1,3}=\sum_{e\ge1}2^{-e}\omega(0,2^e),\quad
\Sigma_{r,r'}=\sum_{e,e'}2^{-e-e'}\omega(2^e,2^{e'})\quad(2\le r\le r'\le3),$$
where $e\ge0$ if $r=2$, $e\ge1$ if $r=3$, and in the same way for $e'$ and $r'$. The numbers of two-line holes with
$3,4,5,6$ vertices are described by
$$\kappa_3=2\Sigma_{1,2}-4,\quad\kappa_4=2\Sigma_{1,3}+\Sigma_{2,2}-1,\quad\kappa_5=2\Sigma_{2,3},\quad\kappa_6=\Sigma_{3,3}.$$
(The numbers $4$ and $1$ are subtracted because the lattice triangles of area $\frac12$ and the lattice
parallelograms of area $1$ belong to several pairs of lines.) The values are
$$\kappa_3=4,\qquad\kappa_4=\frac{257}{49},\qquad\kappa_5=\frac{136}{49},\qquad\kappa_6=\frac{26}{49}.$$

The formal statement concerns the values of these sums.
-/

namespace Lax219221.TwoLineSums

/-- The function `ω`. -/
noncomputable def omega (s s' : ℝ) : ℝ := (3 * max s s' - min s s') / max s s' ^ 2

/-- The term of `Σ_{r,r'}`, `r, r' ≥ 2`, which belongs to the spans `2^e` and `2^e'`. -/
noncomputable def term (x : ℕ × ℕ) : ℝ :=
  (1 / 2) ^ x.1 * (1 / 2) ^ x.2 * omega (2 ^ x.1) (2 ^ x.2)

/-- `Σ_{r,r'}`: `r` and `r'` are the numbers of vertices on the two lines. -/
noncomputable def Sg : ℕ → ℕ → ℝ
  | 1, 2 => ∑' e : ℕ, (1 / 2 : ℝ) ^ e * omega 0 (2 ^ e)
  | 1, 3 => ∑' e : ℕ, (1 / 2 : ℝ) ^ (e + 1) * omega 0 (2 ^ (e + 1))
  | 2, 2 => ∑' x, term x
  | 2, 3 => ∑' x : ℕ × ℕ, term (x.1 + 1, x.2)
  | 3, 3 => ∑' x : ℕ × ℕ, term (x.1 + 1, x.2 + 1)
  | _, _ => 0

/-- The constants `κ_k`. -/
noncomputable def kappa : ℕ → ℝ
  | 3 => 2 * Sg 1 2 - 4
  | 4 => 2 * Sg 1 3 + Sg 2 2 - 1
  | 5 => 2 * Sg 2 3
  | 6 => Sg 3 3
  | _ => 0

/-- The values of the constants `κ_k`. -/
axiom kappa_eq : kappa 3 = 4 ∧ kappa 4 = 257 / 49 ∧ kappa 5 = 136 / 49 ∧ kappa 6 = 26 / 49

end Lax219221.TwoLineSums
