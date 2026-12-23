import KHoles.Line
import Mathlib.Tactic.ComputeDegree

/-!
# One-line holes have at most six vertices

In the paper this is read off from the formulas for `U_t` and `L_t`. Here it follows from the
averages: they have degree at most `4`, and all coefficients of `U_t L_t` are non-negative.
-/

namespace KHoles

open Finset Polynomial

theorem deg_tailMean {w : ℕ} (hw : 1 ≤ w) : (tailMean w ^ 2).natDegree ≤ 4 := by
  rw [tailMean_eq hw]
  refine Polynomial.natDegree_pow_le.trans ?_
  have : (1 + C (2 - 2 * (1 / 2 : ℚ) ^ w) * X + C (1 - 2 * (1 / 2 : ℚ) ^ w) * X ^ 2).natDegree ≤ 2 := by
    compute_degree
  omega

theorem deg_one_add {n m : ℕ} (h : n ≤ m) : ((1 + X : ℚ[X]) ^ n).natDegree ≤ m := by
  refine Polynomial.natDegree_pow_le.trans ?_
  have : (1 + X : ℚ[X]).natDegree ≤ 1 := by compute_degree
  nlinarith

theorem deg_C_mul {c : ℚ} {p : ℚ[X]} {n : ℕ} (h : p.natDegree ≤ n) : (C c * p).natDegree ≤ n :=
  (Polynomial.natDegree_C_mul_le _ _).trans h

theorem deg_leaf (K : Kind) (n : ℕ) : ((1 + X) * (leaf K n - 1)).natDegree ≤ 4 := by
  have h : ∀ μ, ((1 + X) * (B μ - 1)).natDegree ≤ 4 := fun μ => by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (1 + X : ℚ[X]).natDegree ≤ 1 := by compute_degree
    have h2 : (B μ - 1).natDegree ≤ 3 := by unfold B; compute_degree
    omega
  unfold leaf; split_ifs <;> exact h _

theorem deg_Epow (K : Kind) (n : ℕ) : (Epow K n).natDegree ≤ 4 := by
  induction n generalizing K with
  | zero => rw [Epow]; compute_degree!
  | succ n ih =>
    rw [Epow]
    exact Polynomial.natDegree_add_le_of_degree_le (ih _) (deg_C_mul (deg_leaf _ _))

/-- The polynomials `E_t` have degree at most `4`. -/
theorem deg_Avg (K : Kind) (t : ℕ) (ht : 2 ≤ t) : (Avg K t).natDegree ≤ 4 := by
  induction t using Nat.strong_induction_on generalizing K with
  | _ t ih =>
    by_cases hp : ∃ e : ℕ, t = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      cases e with
      | zero => simp at ht
      | succ e => rw [Avg_pow]; exact deg_Epow K e
    push Not at hp
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · have hs : ∀ e : ℕ, s ≠ 2 ^ e := fun e he => hp (e + 1) (by rw [he]; ring)
      have h1 : s ≠ 1 := hs 0
      by_cases hK : K = .F
      · subst hK
        by_cases h3 : s = 3
        · subst h3
          rw [Avg_eq (by norm_num) hasAvg_F_six]
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := deg_one_add (n := 2) (m := 2) le_rfl
          have h2 : (1 + C (1 / 2 : ℚ) * X).natDegree ≤ 1 := by compute_degree
          omega
        · rw [F_even (by omega) h3 hs]; exact ih s (by omega) _ (by omega)
      · rw [Avg_eq (by omega) (hasAvg_G_even hK (by omega) hs (hasAvg_Avg _ (by omega)))]
        exact ih s (by omega) _ (by omega)
    · by_cases hK : K = .F
      · subst hK
        rcases (by omega : s = 1 ∨ s = 2 ∨ 3 ≤ s) with rfl | rfl | h
        · rw [Avg_eq (by norm_num) hasAvg_F_three]; exact deg_one_add (by norm_num)
        · rw [Avg_eq (by norm_num) hasAvg_F_five]
          exact Polynomial.natDegree_add_le_of_degree_le (deg_C_mul (deg_one_add (by norm_num)))
            (deg_C_mul (deg_one_add (by norm_num)))
        · rw [Avg_eq (by omega) (hasAvg_F_odd (by omega) (by omega))]
          have h2 := two_le_log (z := 2 * s + 1) (by omega)
          refine Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_add_le_of_degree_le
            (deg_C_mul (deg_tailMean (by omega))) (deg_C_mul (deg_one_add (by norm_num))))
            (deg_C_mul (deg_one_add ?_))
          rw [eta_eq]; split_ifs <;> norm_num
      · rw [Avg_eq (by omega) (hasAvg_G_odd hK (by omega) (by omega))]
        exact deg_tailMean (one_le_log (by omega))

theorem U_coeff_nonneg (K : Kind) (τ : Signature) (t : ℤ) (k : ℕ) : 0 ≤ (U K τ t).coeff k := by
  rw [U, Polynomial.finsetSum_coeff]
  exact sum_nonneg fun S _ => by rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

theorem P_coeff_nonneg (K : Kind) (τ : Signature) (t : ℤ) (k : ℕ) : 0 ≤ (P K τ t).coeff k := by
  rw [P, L, Polynomial.coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (U_coeff_nonneg _ _ _ _) (U_coeff_nonneg _ _ _ _)

theorem P_coeff_zero (K : Kind) (τ : Signature) {t : ℕ} (ht : 2 ≤ t) {k : ℕ} (hk : 5 ≤ k) :
    (P K τ t).coeff k = 0 := by
  obtain ⟨R, hR⟩ := hasAvg_Avg K (show 0 < t by omega) τ
  have h := congrArg (fun p => p.coeff k) (hR R le_rfl R le_rfl)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at h
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    ((deg_Avg K t ht).trans_lt (by omega)), mul_zero] at h
  have h1 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun n _ =>
    P_coeff_nonneg K (τ.line x n) t k).1 h 0 (by simp)
  have h2 := (sum_eq_zero_iff_of_nonneg fun n _ => P_coeff_nonneg K (τ.line 0 n) t k).1 h1 0 (by simp)
  have e : τ.line 0 0 = τ := by ext l i; rw [line_s]; simp
  rwa [e] at h2

/-- Among the displaced points of a lattice line there are no holes with more than six vertices
whose first and last points are the points `0` and `t` of the line. -/
theorem no_large_line_holes (τ : Signature) (x : ℤ) (r : ℕ) {n : ℤ} (hn : 0 ≤ n) {t : ℕ}
    (ht : 2 ≤ t) {δ : ℝ} (h0 : 0 < δ)
    (hδ : δ * (12 * ((t * (2 ^ r * (2 * n + 1)) : ℤ) : ℝ) + 2) ≤ 1) {k : ℕ} (hk : 7 ≤ k) :
    (holes (fun i => fn .F τ δ (x + i * (2 ^ r * (2 * n + 1)))) t).filter
      (fun H => H.card = k) = ∅ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have := card_line_holes τ x r hn (t := t) (by omega) h0 hδ j
  rw [P_coeff_zero _ _ ht (by omega)] at this
  exact card_eq_zero.1 (by exact_mod_cast this)

end KHoles
