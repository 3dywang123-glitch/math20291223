import Lax219221.Averages
import Lax219221.ConstantSums
import Lax219221.Constants
import Lax219221.HoleNumbers
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.AvgSig

/-!
# The constants as sums over the three kinds of holes
-/

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.ConstantSums Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (p c)
open Lax219221.HoleNumbers (h)
open Polynomial Finset

/--
---
conclusion: Lax219221.ConstantSums.c_eq
---
The average polynomials are unique, so the values of the coefficients are known from the propositions on $E_t$. The sums over the odd numbers,
over the powers of two and over the other even numbers are evaluated by means of $\zeta(2)$ and geometric series. This gives the closed forms for $k=3$ and $k=6$.
For $k=4$ and $k=5$ the relations of Euler type $c_4=2c_3+c_6-\frac32$ and $c_5=c_3+2c_6-1$ are used, which hold for the average
polynomials.
-/
theorem c_eq_proof {E E' : ℕ → ℚ[X]} (hE : ∀ t : ℕ, 2 ≤ t → HasAvg .F t (E t))
    (hE' : ∀ t : ℕ, 2 ≤ t → HasAvg .G t (E' t)) {k : ℕ} (h3 : 3 ≤ k) (h6 : k ≤ 6) :
    (Summable fun t : ℕ => if 2 ≤ t then
      (7 / 9 * ((E t).coeff (k - 2) : ℝ) + 2 / 9 * ((E' t).coeff (k - 2) : ℝ)) / (t : ℝ) ^ 2
        else 0) ∧
    c k = p * (kappa k + lam k + ∑' t : ℕ, if 2 ≤ t then
      (7 / 9 * ((E t).coeff (k - 2) : ℝ) + 2 / 9 * ((E' t).coeff (k - 2) : ℝ)) / (t : ℝ) ^ 2
        else 0) := by
  have e : (fun t : ℕ => if 2 ≤ t then
      (7 / 9 * ((E t).coeff (k - 2) : ℝ) + 2 / 9 * ((E' t).coeff (k - 2) : ℝ)) / (t : ℝ) ^ 2
        else 0) = lineTerm (k - 2) := by
    funext t
    unfold lineTerm
    split_ifs with h
    · rw [cf, cf, Avg_eq (by omega) (hE t h), Avg_eq (by omega) (hE' t h)]
    · rfl
  rw [e]
  refine ⟨summable_line (by omega), ?_⟩
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  · simp only [c, lam, c3_eq]; norm_num
  · simp only [c, lam, c4_eq]; norm_num [Nat.choose]
  · simp only [c, lam, c5_eq]; norm_num [Nat.choose]
  · simp only [c, lam, c6_eq]; norm_num

/-- The constants in terms of the averages `Avg`. -/
theorem c_eq_line {k : ℕ} (h3 : 3 ≤ k) (h6 : k ≤ 6) :
    c k = p * (kappa k + lam k + ∑' t, lineTerm (k - 2) t) :=
  (Lax219221.ConstantSums.c_eq (E := Avg .F) (E' := Avg .G)
    (fun _ h => hasAvg_Avg .F (by omega)) (fun _ h => hasAvg_Avg .G (by omega)) h3 h6).2

end Lax219221Proofs
