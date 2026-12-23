import Lax219221.Averages
import Lax219221.Constants
import Lax219221.TwoLineSums

/-!
---
title: The constants as sums over the three kinds of holes
type: proposition
---
Let $E_t^F$ and $E_t^{F'}$, $t\ge2$, be the average polynomials of the one-line holes, let $\kappa_k$ be the
constants of the two-line holes, and let $\lambda_k=\frac1{24},\frac18,\frac18,\frac1{24}$ for $k=3,4,5,6$ be the constants of
the three-line holes. Then
$$c_k=p\Bigl(\kappa_k+\lambda_k+\sum_{t\ge2}\frac1{t^2}\,[q^{k-2}]\Bigl(\frac79E_t^F(q)+\frac29E_t^{F'}(q)\Bigr)\Bigr)\qquad(k=3,4,5,6).$$
The factor $p/t^2$ is the density of the pairs $P,P+tv$ of points of the grid with a primitive vector
$v=(a,b)$, $a\ge1$, and $\frac79$ and $\frac29$ are the proportions of the vectors for which $v_2(a)$ is even and odd.
-/

namespace Lax219221.ConstantSums

open Lax219221.Signatures Lax219221.Averages Lax219221.TwoLineSums Lax219221.Constants Polynomial

/-- The constants `λ_k`: `1/24, 1/8, 1/8, 1/24` for `k = 3, 4, 5, 6`. -/
noncomputable def lam (k : ℕ) : ℝ := (Nat.choose 3 (k - 3) : ℝ) / 24

/-- The averages exist for all `t ≥ 2`. -/
axiom exists_hasAvg (K : Kind) {t : ℕ} (ht : 2 ≤ t) : ∃ E : ℚ[X], HasAvg K t E

/-- The constants `c_k` as sums over the numbers of two-line, three-line and one-line holes. The
polynomials `E t` and `E' t` are the averages for the types `F` and `F'`. -/
axiom c_eq {E E' : ℕ → ℚ[X]} (hE : ∀ t : ℕ, 2 ≤ t → HasAvg .F t (E t))
    (hE' : ∀ t : ℕ, 2 ≤ t → HasAvg .G t (E' t)) {k : ℕ} (h3 : 3 ≤ k) (h6 : k ≤ 6) :
    (Summable fun t : ℕ => if 2 ≤ t then
      (7 / 9 * ((E t).coeff (k - 2) : ℝ) + 2 / 9 * ((E' t).coeff (k - 2) : ℝ)) / (t : ℝ) ^ 2
        else 0) ∧
    c k = p * (kappa k + lam k + ∑' t : ℕ, if 2 ≤ t then
      (7 / 9 * ((E t).coeff (k - 2) : ℝ) + 2 / 9 * ((E' t).coeff (k - 2) : ℝ)) / (t : ℝ) ^ 2
        else 0)

end Lax219221.ConstantSums
