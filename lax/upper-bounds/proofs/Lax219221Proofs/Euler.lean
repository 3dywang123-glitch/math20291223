import Lax219221.Constants
import Lax219221.EvenSpans
import Lax219221.OddSpansMerged
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.NoLarge
import Lax219221Proofs.Final

/-!
# The relations of Euler type

For `t ≥ 2` the average `E_t` satisfies `E_t(0) = 1`, `E_t(-1) = 0`, and `E_t'(-1)` is `2 / t` if
`t` is a power of two and `0` otherwise. As the degree is at most `4`, the coefficients of `q²` and
`q³` follow from those of `q` and `q⁴`. This gives the constants for `k = 4` and `k = 5`.
-/

namespace Lax219221Proofs

open Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (p c3 c4 c5)
open Lax219221.PowersOfTwo (B)
open Polynomial Finset

/-- `E(0) = 1`, `E(-1) = 0` and `E'(-1) = d`. -/
def Dbl (d : ℚ) (E : ℚ[X]) : Prop :=
  E.eval 0 = 1 ∧ E.eval (-1) = 0 ∧ E.derivative.eval (-1) = d

theorem dbl_sq {E : ℚ[X]} (h0 : E.eval 0 = 1) (h1 : E.eval (-1) = 0) : Dbl 0 (E ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [h0, h1, derivative_pow]

theorem dbl_pow {n : ℕ} (h : 2 ≤ n) : Dbl 0 ((1 + X) ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [derivative_pow]

theorem Dbl.comb {a b d d' : ℚ} {E E' : ℚ[X]} (h : Dbl d E) (h' : Dbl d' E') (hab : a + b = 1) :
    Dbl (a * d + b * d') (C a * E + C b * E') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · simp [h1, h4, hab]
  · simp [h2, h5]
  · simp [h3, h6]

theorem tailMean_val {w : ℕ} (hw : 1 ≤ w) :
    (tailMean w).eval 0 = 1 ∧ (tailMean w).eval (-1) = 0 := by
  rw [tailMean_eq hw]
  constructor
  · simp
  · simp; ring

theorem avg_dbl (t : ℕ) (h : NP t) (K : Kind) (hK : K ≠ .H) : Dbl 0 (Avg K t) := by
  induction t using Nat.strong_induction_on generalizing K with
  | _ t ih =>
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · have hs := NP.double.1 h
      cases K with
      | H => exact absurd rfl hK
      | G => rw [G_even (Nat.pos_of_ne_zero hs.1) hs.2]; exact ih s (by have := hs.1; omega) hs .F (by simp)
      | F =>
        by_cases h3 : s = 3
        · subst h3
          rw [Avg_eq (by norm_num) Lax219221.EvenSpans.hasAvg_six]
          refine ⟨?_, ?_, ?_⟩ <;> simp [derivative_pow]
        · rw [F_even (Nat.pos_of_ne_zero hs.1) h3 hs.2]
          exact ih s (by have := hs.1; omega) hs .G (by simp)
    · have hs := NP.odd.1 h
      cases K with
      | H => exact absurd rfl hK
      | G =>
        rw [Avg_eq (by omega) (hasAvg_G_odd (K := .G) (by simp) (by omega) (by omega))]
        obtain ⟨a, b⟩ := tailMean_val (one_le_log (z := 2 * s + 1) (by omega))
        exact dbl_sq a b
      | F =>
        rcases (by omega : s = 1 ∨ s = 2 ∨ 3 ≤ s) with rfl | rfl | hs3
        · rw [Avg_eq (by norm_num) Lax219221.OddSpansMerged.hasAvg_three]; exact dbl_pow le_rfl
        · rw [Avg_eq (by norm_num) Lax219221.OddSpansMerged.hasAvg_five]
          have := (dbl_pow (n := 2) le_rfl).comb (a := 3 / 4) (b := 1 / 4) (dbl_pow (n := 4) (by norm_num))
            (by norm_num)
          simpa using this
        · rw [Avg_eq (by omega) (hasAvg_F_odd (by omega) (by omega))]
          have hl := two_le_log (z := 2 * s + 1) (by omega)
          obtain ⟨a, b⟩ := tailMean_val (w := Nat.log 2 (2 * s + 1) - 1) (by omega)
          have h1 := dbl_sq a b
          have h2 := dbl_pow (n := 3) (by norm_num)
          have h3 : Dbl 0 ((1 + X) ^ (2 * eta ((2 * s + 1 : ℕ) : ℤ))) := dbl_pow (by unfold eta; split_ifs <;> norm_num)
          obtain ⟨a1, a2, a3⟩ := h1
          obtain ⟨b1, b2, b3⟩ := h2
          obtain ⟨c1, c2, c3⟩ := h3
          refine ⟨?_, ?_, ?_⟩
          · simp only [eval_add, eval_mul, eval_C, a1, b1, c1]; norm_num
          · simp only [eval_add, eval_mul, eval_C, a2, b2, c2]; norm_num
          · simp only [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C, a3, b3, c3]; norm_num

theorem B_val (μ : ℕ) : (B μ).eval 0 = 1 ∧ (B μ).eval (-1) = 0 := by
  unfold B
  constructor
  · simp
  · simp [pow_succ]; ring

theorem leaf_val (K : Kind) (n : ℕ) : (leaf K n).eval 0 = 1 ∧ (leaf K n).eval (-1) = 0 := by
  unfold leaf; split_ifs <;> exact B_val _

theorem epow_dbl (K : Kind) (n : ℕ) : Dbl ((1 / 2) ^ n) (Epow K n) := by
  induction n generalizing K with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> simp [Epow]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih K.next
    obtain ⟨h4, h5⟩ := leaf_val K (n + 1)
    refine ⟨?_, ?_, ?_⟩
    · simp [Epow, h1, h4]
    · simp [Epow, h2]
    · simp only [Epow, derivative_add, derivative_C_mul, derivative_mul, eval_add, eval_mul, eval_C, h3]
      simp [h5, pow_succ]; ring

/-- The coefficients of a polynomial of degree at most `4`. -/
theorem Dbl.coeffs {d : ℚ} {E : ℚ[X]} (h : Dbl d E) (hd : E.natDegree ≤ 4) :
    E.coeff 0 = 1 ∧ E.coeff 2 = 2 * E.coeff 1 + E.coeff 4 - 3 + d ∧
      E.coeff 3 = E.coeff 1 + 2 * E.coeff 4 - 2 + d := by
  obtain ⟨h1, h2, h3⟩ := h
  have e := E.as_sum_range_C_mul_X_pow' (show E.natDegree < 5 by omega)
  generalize E.coeff = f at e ⊢
  rw [e] at h1 h2 h3
  simp only [sum_range_succ, sum_range_zero, zero_add, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    derivative_add, derivative_C_mul, derivative_X_pow, eval_natCast] at h1 h2 h3
  norm_num at h1 h2 h3
  refine ⟨h1, ?_, ?_⟩ <;> linarith

open Classical in
/-- `E_t'(-1)`. -/
noncomputable def dd (t : ℕ) : ℝ := if ∃ n, 2 ^ (n + 1) = t then 2 / (t : ℝ) else 0

theorem dd_pow (n : ℕ) : dd (2 ^ (n + 1)) = (1 / 2) ^ n := by
  unfold dd
  rw [if_pos ⟨n, rfl⟩, pow_succ]
  push_cast
  rw [one_div_pow]; field_simp

theorem pow_or_NP {t : ℕ} (ht : 2 ≤ t) : (∃ n, 2 ^ (n + 1) = t) ∨ NP t := by
  by_cases h : ∃ n, 2 ^ (n + 1) = t
  · exact Or.inl h
  · refine Or.inr ⟨by omega, fun e he => ?_⟩
    cases e with
    | zero => simp at he; omega
    | succ e => exact h ⟨e, he.symm⟩

/-- The relations between the coefficients of the averages. -/
theorem cf_euler {K : Kind} (hK : K ≠ .H) {t : ℕ} (ht : 2 ≤ t) :
    cf K 0 t = 1 ∧ cf K 2 t = 2 * cf K 1 t + cf K 4 t - 3 + dd t ∧
      cf K 3 t = cf K 1 t + 2 * cf K 4 t - 2 + dd t := by
  obtain ⟨d, h, hd⟩ : ∃ d : ℚ, Dbl d (Avg K t) ∧ (d : ℝ) = dd t := by
    rcases pow_or_NP ht with ⟨n, rfl⟩ | h
    · refine ⟨(1 / 2) ^ n, by rw [Avg_pow]; exact epow_dbl K n, ?_⟩
      rw [dd_pow]; push_cast; rfl
    · refine ⟨0, avg_dbl t h K hK, ?_⟩
      unfold dd
      rw [if_neg]
      · simp
      · rintro ⟨n, hn⟩; exact h.2 (n + 1) hn.symm
  obtain ⟨h0, h2, h3⟩ := h.coeffs (deg_Avg K t ht)
  unfold cf
  rw [h0, h2, h3, ← hd]
  push_cast
  exact ⟨rfl, rfl, rfl⟩

/-- `1 / t²` for `t ≥ 2`. -/
noncomputable def zz (t : ℕ) : ℝ := if 2 ≤ t then 1 / (t : ℝ) ^ 2 else 0

/-- `E_t'(-1) / t²` for `t ≥ 2`. -/
noncomputable def yy (t : ℕ) : ℝ := if 2 ≤ t then dd t / (t : ℝ) ^ 2 else 0

theorem hasSum_zz : HasSum zz (Real.pi ^ 2 / 6 - 1) := by
  convert hasSum_zeta.sub (hasSum_ite_eq 1 (1 : ℝ)) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  funext t
  unfold zz
  rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | h
  · norm_num
  · norm_num
  · rw [if_pos h, if_neg (by omega), sub_zero]

theorem hasSum_yy : HasSum yy (2 / 7) := by
  have hi : Function.Injective fun n : ℕ => 2 ^ (n + 1) := fun a b h => by
    simpa using Nat.pow_right_injective le_rfl h
  rw [← hi.hasSum_iff (f := yy)]
  · convert geo8.mul_left (1 / 4) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
    · funext n
      have h : 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
      simp only [Function.comp, yy]
      rw [if_pos h, dd_pow]
      push_cast
      rw [div_eq_mul_inv, ← inv_pow, ← inv_pow, ← pow_mul, show (1 / 8 : ℝ) = 1 / 2 * (2⁻¹) ^ 2 by norm_num,
        mul_pow, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring, pow_add]
      norm_num; ring
    · norm_num
  · intro t ht
    have h : dd t = 0 := by unfold dd; exact if_neg fun ⟨n, hn⟩ => ht ⟨n, hn⟩
    unfold yy
    rw [h]; simp

theorem lineTerm_zero (t : ℕ) : lineTerm 0 t = zz t := by
  unfold lineTerm zz
  split_ifs with h
  · rw [(cf_euler (K := .F) (by simp) h).1, (cf_euler (K := .G) (by simp) h).1]; norm_num
  · rfl

theorem lineTerm_two (t : ℕ) :
    lineTerm 2 t = 2 * lineTerm 1 t + lineTerm 4 t - 3 * zz t + yy t := by
  unfold lineTerm zz yy
  split_ifs with h
  · rw [(cf_euler (K := .F) (by simp) h).2.1, (cf_euler (K := .G) (by simp) h).2.1]; ring
  · norm_num

theorem lineTerm_three (t : ℕ) :
    lineTerm 3 t = lineTerm 1 t + 2 * lineTerm 4 t - 2 * zz t + yy t := by
  unfold lineTerm zz yy
  split_ifs with h
  · rw [(cf_euler (K := .F) (by simp) h).2.2, (cf_euler (K := .G) (by simp) h).2.2]; ring
  · norm_num

theorem summable_line_one : Summable (lineTerm 1) := (line_sum sum_pow_one sum_other_one).summable

theorem summable_line_four : Summable (lineTerm 4) := (line_sum sum_pow_four sum_other_four).summable

theorem hasSum_line_two : HasSum (lineTerm 2)
    (2 * ∑' t, lineTerm 1 t + ∑' t, lineTerm 4 t - 3 * (Real.pi ^ 2 / 6 - 1) + 2 / 7) := by
  have := (((summable_line_one.hasSum.mul_left 2).add summable_line_four.hasSum).sub
    (hasSum_zz.mul_left 3)).add hasSum_yy
  convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  funext t; exact lineTerm_two t

theorem hasSum_line_three : HasSum (lineTerm 3)
    (∑' t, lineTerm 1 t + 2 * ∑' t, lineTerm 4 t - 2 * (Real.pi ^ 2 / 6 - 1) + 2 / 7) := by
  have := ((summable_line_one.hasSum.add (summable_line_four.hasSum.mul_left 2)).sub
    (hasSum_zz.mul_left 2)).add hasSum_yy
  convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  funext t; exact lineTerm_three t

/-- The constant `c_4` is the limit in (18) for `k = 4`. -/
theorem c4_eq : c4 = p * (kappa 4 + 3 / 24 + ∑' t, lineTerm 2 t) := by
  rw [hasSum_line_two.tsum_eq, c4, c3_eq, c6_eq, kappa_eq.1, kappa_eq.2.1, kappa_eq.2.2.2]
  linear_combination (1 / 2 : ℝ) * p_mul

/-- The constant `c_5` is the limit in (18) for `k = 5`. -/
theorem c5_eq : c5 = p * (kappa 5 + 3 / 24 + ∑' t, lineTerm 3 t) := by
  rw [hasSum_line_three.tsum_eq, c5, c3_eq, c6_eq, kappa_eq.1, kappa_eq.2.2.1, kappa_eq.2.2.2]
  linear_combination (1 / 3 : ℝ) * p_mul

end Lax219221Proofs
