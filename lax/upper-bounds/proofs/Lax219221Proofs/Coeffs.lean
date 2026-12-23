import Lax219221.Averages
import Lax219221.ConstantSums
import Lax219221.EvenSpans
import Lax219221.OddSpans
import Lax219221.OddSpansMerged
import Lax219221.OneLineHoles
import Lax219221.Signatures
import Lax219221Proofs.AverageF
import Lax219221Proofs.AveragePow
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The averages for all `t ≥ 2`, and the coefficients used in Section 8

`Avg K t` is the polynomial `E_t` of the paper. Its values are given by Propositions 11 to 14.
-/

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.OneLineHoles Lax219221.Signatures
open Polynomial Finset

theorem HasAvg.unique {K : Kind} {t : ℤ} {E E' : ℚ[X]} (h : HasAvg K t E) (h' : HasAvg K t E') :
    E = E' := by
  -- some signature
  let τ : Signature :=
    { s := fun l i => if i / 2 ^ l % 2 = 0 then 1 else -1
      sign := fun l i => by split_ifs <;> simp
      anti := fun l i => by
        have h1 : (i + 2 ^ l) / 2 ^ l = i / 2 ^ l + 1 := by
          rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by positivity)]
        rw [h1]
        rcases Int.emod_two_eq_zero_or_one (i / 2 ^ l) with h | h
        · rw [ite_cond_eq_false _ _ (by simp; omega), ite_cond_eq_true _ _ (by simp [h])]
        · rw [ite_cond_eq_true _ _ (by simp; omega), ite_cond_eq_false _ _ (by simp [h])]; rfl }
  obtain ⟨a, ha⟩ := h τ
  obtain ⟨b, hb⟩ := h' τ
  have h1 := ha (max a b) (le_max_left _ _) (max a b) (le_max_left _ _)
  rw [hb (max a b) (le_max_right _ _) (max a b) (le_max_right _ _)] at h1
  exact (mul_left_cancel₀ (by rw [Ne, C_eq_zero]; positivity) h1).symm

end Lax219221Proofs

namespace Lax219221.Averages.HasAvg
export Lax219221Proofs.HasAvg (unique)
end Lax219221.Averages.HasAvg

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.OneLineHoles Lax219221.Signatures
open Polynomial Finset

/-- `log₂` in the form in which it is used in Propositions 11 and 12. -/
theorem pow_lt_iff {z : ℕ} (hz : z % 2 = 1) (h3 : 3 ≤ z) (e : ℕ) :
    2 ^ e < z ↔ e ≤ Nat.log 2 z := by
  rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
  refine ⟨le_of_lt, fun h => lt_of_le_of_ne h ?_⟩
  rintro rfl
  cases e with
  | zero => omega
  | succ e => rw [pow_succ] at hz; omega

theorem one_le_log {z : ℕ} (h3 : 3 ≤ z) : 1 ≤ Nat.log 2 z := by
  rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; omega

theorem two_le_log {z : ℕ} (h3 : 4 ≤ z) : 2 ≤ Nat.log 2 z := by
  rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; omega

theorem tailMean_eq {w : ℕ} (hw : 1 ≤ w) :
    tailMean w = 1 + C (2 - 2 * (1 / 2 : ℚ) ^ w) * X + C (1 - 2 * (1 / 2 : ℚ) ^ w) * X ^ 2 := by
  have h1 : ∀ w : ℕ, ∑ e ∈ range w, (1 / 2 : ℚ) ^ e = 2 - 2 * (1 / 2 : ℚ) ^ w := by
    intro w
    induction w with
    | zero => norm_num
    | succ w ih => rw [sum_range_succ, ih, pow_succ]; ring
  have h2 : ∑ e ∈ Ico 1 w, (1 / 2 : ℚ) ^ e = 1 - 2 * (1 / 2 : ℚ) ^ w := by
    have := h1 w
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at this
    simp only [pow_zero, zero_add] at this
    linarith
  rw [tailMean, ← sum_mul, ← sum_mul, ← map_sum, ← map_sum, h1, h2]

theorem eta_eq (z : ℕ) : eta z = if z % 12 = 1 ∨ z % 12 = 11 then 2 else 1 :=
  if_congr (by omega) rfl rfl

/-- The two forms of the polynomial for odd `z ≥ 7` and the type `F`. -/
theorem merged_eq {z : ℕ} (h7 : 7 ≤ z) :
    (C (1 / 4) * tailMean (Nat.log 2 z - 1) ^ 2 + C (1 / 2) * (1 + X) ^ 3 +
      C (1 / 4) * (1 + X) ^ (2 * eta z) : ℚ[X]) =
    C (1 / 4) * (1 + C (2 - 4 * (1 / 2) ^ Nat.log 2 z) * X +
        C (1 - 4 * (1 / 2) ^ Nat.log 2 z) * X ^ 2) ^ 2 +
      C (1 / 2) * (1 + X) ^ 3 +
      C (1 / 4) * (1 + X) ^ (if z % 12 = 1 ∨ z % 12 = 11 then 4 else 2) := by
  have h1 := two_le_log (z := z) (by omega)
  have h2 : (1 / 2 : ℚ) ^ (Nat.log 2 z - 1) = 2 * (1 / 2 : ℚ) ^ Nat.log 2 z := by
    obtain ⟨w, hw⟩ : ∃ w, Nat.log 2 z = w + 1 := ⟨Nat.log 2 z - 1, by omega⟩
    rw [hw, Nat.add_sub_cancel, pow_succ]; ring
  have h3 : 2 * eta z = if z % 12 = 1 ∨ z % 12 = 11 then 4 else 2 := by
    rw [eta_eq]; split_ifs <;> rfl
  have h4 : ∀ x : ℚ, 2 * (2 * x) = 4 * x := fun x => by ring
  rw [tailMean_eq (by omega), h2, h3, h4]

/-- Proposition 11 for odd `z ≥ 3`. -/
theorem hasAvg_G_odd_aux {K : Kind} (hK : K ≠ .F) {z : ℕ} (hz : z % 2 = 1) (h3 : 3 ≤ z) :
    HasAvg K z (tailMean (Nat.log 2 z) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, z = 2 * m + 1 := ⟨z / 2, by omega⟩
  have := hasAvg_odd_G hK (m := m) (w := Nat.log 2 (2 * m + 1)) (fun e => by
    have := pow_lt_iff hz h3 (e + 1)
    rw [Nat.succ_le_iff] at this
    rw [← this]; exact_mod_cast Iff.rfl)
  exact_mod_cast this

/-- Proposition 12 for odd `z ≥ 7`. -/
theorem hasAvg_F_odd_aux {z : ℕ} (hz : z % 2 = 1) (h7 : 7 ≤ z) :
    HasAvg .F z (C (1 / 4) * tailMean (Nat.log 2 z - 1) ^ 2 + C (1 / 2) * (1 + X) ^ 3 +
      C (1 / 4) * (1 + X) ^ (2 * eta z)) := by
  obtain ⟨m, rfl⟩ : ∃ m, z = 2 * m + 1 := ⟨z / 2, by omega⟩
  have h1 := two_le_log (z := 2 * m + 1) (by omega)
  have := hasAvg_odd_F (m := m) (w := Nat.log 2 (2 * m + 1) - 1) (by omega) (fun e => by
    have := pow_lt_iff hz (by omega) (e + 2)
    rw [show e < Nat.log 2 (2 * m + 1) - 1 ↔ e + 2 ≤ Nat.log 2 (2 * m + 1) by omega, ← this]
    exact_mod_cast Iff.rfl)
  exact_mod_cast this

/--
---
conclusion: Lax219221.OddSpans.hasAvg_odd
---
Suppose that $\tau_0(0)=-1$; then $\tau_0(t)=1$. The interior vertices of an upper chain are even and form a cap which ends
at a given place, and the interior vertices of a lower chain form a cup which begins at the other end. The two are independent, and the average of the
polynomial of the caps which end at a given place is $1+(2-2^{1-w})q+(1-2^{1-w})q^2$.
-/
theorem hasAvg_odd_proof {K : Kind} (hK : K ≠ .F) {t : ℕ} (ht : t % 2 = 1) (h3 : 3 ≤ t) :
    HasAvg K t ((1 + C (2 - 2 * (1 / 2) ^ Nat.log 2 t) * X +
      C (1 - 2 * (1 / 2) ^ Nat.log 2 t) * X ^ 2) ^ 2) := by
  rw [← tailMean_eq (one_le_log h3)]
  exact hasAvg_G_odd_aux hK ht h3

/-- The averages for odd `z ≥ 3` and the types `F'` and `H`. -/
theorem hasAvg_G_odd {K : Kind} (hK : K ≠ .F) {z : ℕ} (hz : z % 2 = 1) (h3 : 3 ≤ z) :
    HasAvg K z (tailMean (Nat.log 2 z) ^ 2) := by
  rw [tailMean_eq (one_le_log h3)]
  exact Lax219221.OddSpans.hasAvg_odd hK hz h3

/--
---
conclusion: Lax219221.OddSpansMerged.hasAvg_odd
---
The values of $g=2\tau_0+\tau_1$ at the two ends are $-1$ or $-3$ and $1$ or $3$, and the four combinations occur equally
often. For the values $-1$ and $1$ the interior vertices form caps as in the case of the type $F'$. In the other cases the chains are determined
directly from the leading terms.
-/
theorem hasAvg_odd_merged_proof {t : ℕ} (ht : t % 2 = 1) (h7 : 7 ≤ t) :
    HasAvg .F t (C (1 / 4) * (1 + C (2 - 4 * (1 / 2) ^ Nat.log 2 t) * X +
        C (1 - 4 * (1 / 2) ^ Nat.log 2 t) * X ^ 2) ^ 2 +
      C (1 / 2) * (1 + X) ^ 3 +
      C (1 / 4) * (1 + X) ^ (if t % 12 = 1 ∨ t % 12 = 11 then 4 else 2)) := by
  rw [← merged_eq h7]
  exact hasAvg_F_odd_aux ht h7

/-- The averages for odd `z ≥ 7` and the type `F`. -/
theorem hasAvg_F_odd {z : ℕ} (hz : z % 2 = 1) (h7 : 7 ≤ z) :
    HasAvg .F z (C (1 / 4) * tailMean (Nat.log 2 z - 1) ^ 2 + C (1 / 2) * (1 + X) ^ 3 +
      C (1 / 4) * (1 + X) ^ (2 * eta z)) := by
  rw [merged_eq h7]
  exact Lax219221.OddSpansMerged.hasAvg_odd hz h7

theorem cast_ne_pow {t : ℕ} (h : ∀ e : ℕ, t ≠ 2 ^ e) : ∀ e : ℕ, (t : ℤ) ≠ 2 ^ e := fun e he =>
  h e (by exact_mod_cast he)

/-- Proposition 13 for the types `F'` and `H`. -/
theorem hasAvg_G_even_aux {K : Kind} (hK : K ≠ .F) {t : ℕ} (ht : 0 < t) (hp : ∀ e : ℕ, t ≠ 2 ^ e)
    {E : ℚ[X]} (h : HasAvg K.next t E) : HasAvg K (2 * t : ℕ) E := by
  have := h.double (K := K) fun σ => P_even_G K σ hK (by exact_mod_cast ht) (cast_ne_pow hp)
  exact_mod_cast this

/-- Proposition 13 for the type `F`. -/
theorem hasAvg_F_even_aux {t : ℕ} (h3 : t ≠ 3) (ht : 0 < t) (hp : ∀ e : ℕ, t ≠ 2 ^ e)
    {E : ℚ[X]} (h : HasAvg .G t E) : HasAvg .F (2 * t : ℕ) E := by
  have h1 : t ≠ 1 := hp 0
  have : HasAvg .F (2 * (t : ℤ)) E := by
    refine HasAvg.double (K := .F) h fun σ => ?_
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · push_cast
      refine P_even_F_four σ (by omega) (cast_ne_pow fun e he => hp (e + 1) ?_)
      rw [he]; ring
    · exact P_even_F_two σ (by omega) (by omega)
  exact_mod_cast this

/--
---
conclusion: Lax219221.EvenSpans.hasAvg_even
---
Let $\tau_0(0)=-1$. The odd numbers lie above the pair $0,2t$, and $L_{2t}$ is given by the restriction to the even numbers.
For the upper chains it is shown that an interior vertex which is odd would have too many odd numbers above it. So $U_{2t}$ is given by the
restriction, too. The only exception is $2t=6$ for the type $F$.
-/
theorem hasAvg_even_proof {K : Kind} {t : ℕ} (ht : 0 < t) (hp : ∀ e : ℕ, t ≠ 2 ^ e)
    (h3 : K = .F → t ≠ 3) {E : ℚ[X]} (h : HasAvg K.next t E) : HasAvg K (2 * t : ℕ) E := by
  by_cases hK : K = .F
  · subst hK; exact hasAvg_F_even_aux (h3 rfl) ht hp h
  · exact hasAvg_G_even_aux hK ht hp h

/-- The averages for even spans, for the types `F'` and `H`. -/
theorem hasAvg_G_even {K : Kind} (hK : K ≠ .F) {t : ℕ} (ht : 0 < t) (hp : ∀ e : ℕ, t ≠ 2 ^ e)
    {E : ℚ[X]} (h : HasAvg K.next t E) : HasAvg K (2 * t : ℕ) E :=
  Lax219221.EvenSpans.hasAvg_even ht hp (fun h => absurd h hK) h

/-- The averages for even spans, for the type `F`. -/
theorem hasAvg_F_even {t : ℕ} (h3 : t ≠ 3) (ht : 0 < t) (hp : ∀ e : ℕ, t ≠ 2 ^ e)
    {E : ℚ[X]} (h : HasAvg .G t E) : HasAvg .F (2 * t : ℕ) E :=
  Lax219221.EvenSpans.hasAvg_even (K := .F) ht hp (fun _ => h3) h

/-- For every `t ≥ 1` and every type the average exists. -/
theorem exists_avg (t : ℕ) (ht : 0 < t) (K : Kind) : ∃ E, HasAvg K t E := by
  by_cases h1 : t = 1
  · subst h1
    refine ⟨1, hasAvg_iff.2 fun τ => (Mean₂.const 1).congr fun x n => ?_⟩
    rw [P, U_eq_one _ _ (by intro k; push_cast; omega), L,
      U_eq_one _ _ (by intro k; push_cast; omega), one_mul]
  induction t using Nat.strong_induction_on generalizing K with
  | _ t ih =>
    by_cases hp : ∃ e : ℕ, t = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      cases e with
      | zero => exact absurd rfl h1
      | succ n => exact ⟨_, by exact_mod_cast hasAvg_Epow K n⟩
    push Not at hp
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · have hs : ∀ e : ℕ, s ≠ 2 ^ e := fun e he => hp (e + 1) (by rw [he]; ring)
      obtain ⟨E, hE⟩ := ih s (by omega) (by omega) K.next (hs 0)
      by_cases hK : K = .F
      · subst hK
        by_cases h3 : s = 3
        · subst h3; exact ⟨_, Lax219221.EvenSpans.hasAvg_six⟩
        · exact ⟨E, hasAvg_F_even h3 (by omega) hs hE⟩
      · exact ⟨E, hasAvg_G_even hK (by omega) hs hE⟩
    · by_cases hK : K = .F
      · subst hK
        rcases (by omega : s = 1 ∨ s = 2 ∨ 3 ≤ s) with rfl | rfl | h
        · exact ⟨_, Lax219221.OddSpansMerged.hasAvg_three⟩
        · exact ⟨_, Lax219221.OddSpansMerged.hasAvg_five⟩
        · exact ⟨_, hasAvg_F_odd (by omega) (by omega)⟩
      · exact ⟨_, hasAvg_G_odd hK (by omega) (by omega)⟩

/--
---
conclusion: Lax219221.ConstantSums.exists_hasAvg
---
The averages for odd $t$, for powers of two and for the other even numbers are known. The last case is reduced to $t/2$.
-/
theorem exists_hasAvg_proof (K : Kind) {t : ℕ} (ht : 2 ≤ t) : ∃ E : ℚ[X], HasAvg K t E :=
  exists_avg t (by omega) K

open Classical in
/-- `E_t^K(q)`: the average of `U_t(q) L_t(q)` for functions of type `K`. -/
noncomputable def Avg (K : Kind) (t : ℕ) : ℚ[X] :=
  if h : 0 < t then (exists_avg t h K).choose else 0

theorem hasAvg_Avg (K : Kind) {t : ℕ} (ht : 0 < t) : HasAvg K t (Avg K t) := by
  rw [Avg, dite_cond_eq_true (by simp [ht])]
  exact (exists_avg t ht K).choose_spec

theorem Avg_eq {K : Kind} {t : ℕ} {E : ℚ[X]} (ht : 0 < t) (h : HasAvg K t E) : Avg K t = E :=
  (hasAvg_Avg K ht).unique h

/-! ### Closed form of `tailMean`, and coefficients -/

/-- The coefficients of `q` and `q⁴` of a square of a quadratic polynomial. -/
theorem coeff_sq (a b : ℚ) :
    ((1 + C a * X + C b * X ^ 2) ^ 2).coeff 1 = 2 * a ∧
    ((1 + C a * X + C b * X ^ 2) ^ 2).coeff 4 = b ^ 2 := by
  have : (1 + C a * X + C b * X ^ 2) ^ 2 = C 1 + C (2 * a) * X ^ 1 + C (a ^ 2 + 2 * b) * X ^ 2 +
      C (2 * a * b) * X ^ 3 + C (b ^ 2) * X ^ 4 := by
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat]; ring
  rw [this]
  constructor <;> simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C] <;> norm_num

theorem coeff_one_add_pow (n k : ℕ) : ((1 + X : ℚ[X]) ^ n).coeff k = (n.choose k : ℚ) := by
  rw [add_comm, Polynomial.coeff_X_add_one_pow]

theorem G_odd {z : ℕ} (hz : z % 2 = 1) (h3 : 3 ≤ z) :
    (Avg .G z).coeff 1 = 4 - 4 * (1 / 2 : ℚ) ^ Nat.log 2 z ∧
    (Avg .G z).coeff 4 = (1 - 2 * (1 / 2 : ℚ) ^ Nat.log 2 z) ^ 2 := by
  rw [Avg_eq (by omega) (hasAvg_G_odd (K := .G) (by simp) hz h3), tailMean_eq (one_le_log h3),
    (coeff_sq _ _).1, (coeff_sq _ _).2]
  exact ⟨by ring, rfl⟩

/-- `ι(z)`: the indicator function of `z ≡ ±1 (mod 12)`. -/
def iota (z : ℕ) : ℚ := if z % 12 = 1 ∨ z % 12 = 11 then 1 else 0

theorem F_odd {z : ℕ} (hz : z % 2 = 1) (h7 : 7 ≤ z) :
    (Avg .F z).coeff 1 = 3 - 2 * (1 / 2 : ℚ) ^ Nat.log 2 z + 1 / 2 * iota z ∧
    (Avg .F z).coeff 4 = 1 / 4 * (1 - 4 * (1 / 2 : ℚ) ^ Nat.log 2 z) ^ 2 + 1 / 4 * iota z := by
  have h1 := two_le_log (z := z) (by omega)
  have h2 : (1 / 2 : ℚ) ^ (Nat.log 2 z - 1) = 2 * (1 / 2 : ℚ) ^ Nat.log 2 z := by
    obtain ⟨w, hw⟩ : ∃ w, Nat.log 2 z = w + 1 := ⟨Nat.log 2 z - 1, by omega⟩
    rw [hw, Nat.add_sub_cancel, pow_succ]; ring
  rw [Avg_eq (by omega) (hasAvg_F_odd hz h7), tailMean_eq (by omega), h2]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, (coeff_sq _ _).1, (coeff_sq _ _).2, coeff_one_add_pow,
    eta_eq, iota]
  split_ifs <;> norm_num [Nat.choose] <;> constructor <;> ring

theorem F_three : (Avg .F 3).coeff 1 = 2 ∧ (Avg .F 3).coeff 4 = 0 := by
  rw [Avg_eq (by norm_num) Lax219221.OddSpansMerged.hasAvg_three, coeff_one_add_pow, coeff_one_add_pow]
  norm_num [Nat.choose]

theorem F_five : (Avg .F 5).coeff 1 = 5 / 2 ∧ (Avg .F 5).coeff 4 = 1 / 4 := by
  rw [Avg_eq (by norm_num) Lax219221.OddSpansMerged.hasAvg_five]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_one_add_pow]
  norm_num [Nat.choose]

theorem F_six : (Avg .F 6).coeff 1 = 5 / 2 ∧ (Avg .F 6).coeff 4 = 0 := by
  rw [Avg_eq (by norm_num) Lax219221.EvenSpans.hasAvg_six]
  have : ((1 + X) ^ 2 * (1 + C (1 / 2) * X) : ℚ[X]) =
      (1 + X) ^ 2 + C (1 / 2) * ((1 + X) ^ 2 * X) := by ring
  rw [this]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_one_add_pow, Polynomial.coeff_mul_X]
  norm_num [Nat.choose]

/-- Even `t` which are not powers of two. -/
theorem G_even {s : ℕ} (hs : 0 < s) (hp : ∀ e : ℕ, s ≠ 2 ^ e) : Avg .G (2 * s) = Avg .F s :=
  Avg_eq (by omega) (hasAvg_G_even (by simp) hs hp (hasAvg_Avg .F hs))

theorem F_even {s : ℕ} (hs : 0 < s) (h3 : s ≠ 3) (hp : ∀ e : ℕ, s ≠ 2 ^ e) :
    Avg .F (2 * s) = Avg .G s :=
  Avg_eq (by omega) (hasAvg_F_even h3 hs hp (hasAvg_Avg .G hs))

theorem F_G_three : (Avg .G 3).coeff 1 = 2 ∧ (Avg .G 3).coeff 4 = 0 := by
  have := G_odd (z := 3) (by norm_num) (by norm_num)
  have h : Nat.log 2 3 = 1 := by decide
  rw [h] at this
  norm_num at this ⊢
  exact this

theorem Avg_pow (K : Kind) (n : ℕ) : Avg K (2 ^ (n + 1)) = Epow K n :=
  Avg_eq (by positivity) (by exact_mod_cast hasAvg_Epow K n)

end Lax219221Proofs
