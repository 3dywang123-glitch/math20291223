import KHoles.ConstPow
import KHoles.Zeta
import KHoles.TwoLine
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The four constants (Section 8, and (2), (3) in the introduction)
-/

namespace KHoles

open Real Finset

/-- The coefficient of `q^k` in `7/9 E^F_t + 2/9 E^{F'}_t`, divided by `t²`, for `t ≥ 2`. -/
noncomputable def lineTerm (k t : ℕ) : ℝ :=
  if 2 ≤ t then (7 / 9 * cf .F k t + 2 / 9 * cf .G k t) / (t : ℝ) ^ 2 else 0

theorem cf_pow (K : Kind) (k n : ℕ) : cf K k (2 ^ (n + 1)) = cp K k n := by
  rw [cf, cp, Avg_pow]

/-- The sum over `t ≥ 2` consists of the powers of two and the other numbers. -/
theorem line_sum {k : ℕ} {a b : ℝ}
    (h1 : HasSum (fun n => (7 / 9 * cp .F k n + 2 / 9 * cp .G k n) * (1 / 4) ^ (n + 1)) a)
    (h2 : HasSum (fun t => 7 / 9 * npart (cf .F k) t + 2 / 9 * npart (cf .G k) t) b) :
    HasSum (lineTerm k) (a + b) := by
  classical
  have hi : Function.Injective fun n : ℕ => 2 ^ (n + 1) := fun a b h => by
    simpa using Nat.pow_right_injective le_rfl h
  let g : ℕ → ℝ := fun t => if ∃ n, 2 ^ (n + 1) = t then lineTerm k t else 0
  have h3 : HasSum g a := by
    rw [← hi.hasSum_iff (f := g)]
    · convert h1 using 1
      funext n
      have h : 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
      have e : (1 / 4 : ℝ) ^ (n + 1) = (((2 ^ (n + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
        push_cast; rw [← pow_mul, mul_comm, pow_mul, one_div, inv_pow]; norm_num
      simp only [Function.comp, g]
      rw [ite_eq_left ⟨n, rfl⟩, lineTerm, ite_eq_left h, cf_pow, cf_pow, e]; rfl
    · intro t ht
      exact ite_eq_right fun ⟨n, hn⟩ => ht ⟨n, hn⟩
  convert h3.add h2 using 1
  funext t
  by_cases ht : NP t
  · have h2 : 2 ≤ t := by
      have := ht.1; have := ht.2 0; simp at this; omega
    have h4 : ¬∃ n, 2 ^ (n + 1) = t := fun ⟨n, hn⟩ => ht.2 (n + 1) hn.symm
    simp only [g, npart]
    rw [ite_eq_right h4, ite_eq_left ht, ite_eq_left ht, lineTerm, ite_eq_left h2]; ring
  · simp only [g, npart]
    rw [ite_eq_right ht, ite_eq_right ht]
    by_cases h4 : ∃ n, 2 ^ (n + 1) = t
    · rw [ite_eq_left h4]; ring
    · rw [ite_eq_right h4, lineTerm, ite_eq_right]; · ring
      intro h2
      apply ht
      refine ⟨by omega, fun e he => ?_⟩
      cases e with
      | zero => simp at he; omega
      | succ e => exact h4 ⟨e, he.symm⟩

/-- `p = 3 / π²`. -/
noncomputable def p : ℝ := 3 / π ^ 2

/-- The constants `c_k` for `k = 3` and `k = 6`, as in (18) of the paper: two-line, three-line
and one-line holes. -/
noncomputable def c3 : ℝ := p * (kappa 3 + 1 / 24 + ∑' t, lineTerm 1 t)

@[inherit_doc c3]
noncomputable def c6 : ℝ := p * (kappa 6 + 1 / 24 + ∑' t, lineTerm 4 t)

/-- `c_4` is obtained from `c_3` and `c_6` by the relations of Euler type. -/
noncomputable def c4 : ℝ := 2 * c3 + c6 - 3 / 2

/-- `c_5` is obtained from `c_3` and `c_6` by the relations of Euler type. -/
noncomputable def c5 : ℝ := c3 + 2 * c6 - 1

theorem p_mul : p * π ^ 2 = 3 := by
  rw [p]; have := pi_pos; field_simp

theorem c3_eq : c3 = 5 / 3 + (2 + √3) / 27 - p * (259 / 648 + 32 / 9 * beta) := by
  rw [c3, (line_sum sum_pow_one sum_other_one).tsum_eq, kappa_eq.1, alpha_eq, chi_eq]
  linear_combination (40 / 72 + 4 / 9 * (2 + √3) / 36) * p_mul

theorem c6_eq : c6 = 1 / 4 + (2 + √3) / 54 -
    p * (260869 / 793800 + 32 / 9 * beta - 16 / 3 * gamma) := by
  rw [c6, (line_sum sum_pow_four sum_other_four).tsum_eq, kappa_eq.2.2.2, alpha_eq, chi_eq]
  linear_combination (2 / 24 + 2 / 9 * (2 + √3) / 36) * p_mul

/-! ### Numerical bounds -/

/-- The partial sums of `β` and `γ`, in rational arithmetic, with the weights `u` and `v`. -/
def ps (u v : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => ps u v n + (u * (1 / 2) ^ Nat.log 2 (2 * n + 3) - v * (1 / 4) ^ Nat.log 2 (2 * n + 3)) /
      ((2 * n + 3 : ℕ) : ℚ) ^ 2

theorem ps_eq (u v : ℚ) (n : ℕ) : ((ps u v n : ℚ) : ℝ) = ∑ k ∈ range n,
    (u * ((1 / 2 : ℝ) ^ Nat.log 2 (odd k) / (odd k : ℝ) ^ 2) -
      v * ((1 / 4 : ℝ) ^ Nat.log 2 (odd k) / (odd k : ℝ) ^ 2)) := by
  induction n with
  | zero => simp [ps]
  | succ n ih => rw [sum_range_succ, ← ih, ps]; unfold odd; push_cast; ring

/-- If `v ≤ 2 u`, then the terms of `u β - v γ` are not negative. -/
theorem ps_le {u v : ℚ} (h0 : 0 ≤ v) (h : v ≤ 2 * u) (n : ℕ) :
    ((ps u v n : ℚ) : ℝ) ≤ u * beta - v * gamma := by
  rw [ps_eq]
  refine sum_le_hasSum _ (fun k _ => ?_)
    ((hasSum_beta.mul_left (u : ℝ)).sub (hasSum_gamma.mul_left (v : ℝ)))
  have h1 : 1 ≤ Nat.log 2 (odd k) := one_le_log (by unfold odd; omega)
  have h2 : (1 / 2 : ℝ) ^ Nat.log 2 (odd k) ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h1
  have h3 : (0 : ℝ) < (1 / 2) ^ Nat.log 2 (odd k) := by positivity
  have h0' : (0 : ℝ) ≤ v := by exact_mod_cast h0
  have h' : (v : ℝ) ≤ 2 * u := by exact_mod_cast h
  rw [← quarter_pow, ← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  refine div_nonneg ?_ (by positivity)
  nlinarith [mul_nonneg h0' h3.le, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0' h3.le),
    mul_le_mul_of_nonneg_right h' h3.le]

theorem p_bounds : 0.303963550 < p := by
  have h1 := pi_lt_d20
  have h2 := pi_pos
  rw [p, lt_div_iff₀ (by positivity)]
  nlinarith

theorem sqrt_three_lt : √3 < 1.7320508076 := by
  rw [sqrt_lt' (by norm_num)]; norm_num

theorem ps3 : (758237 / 10000000 : ℚ) < ps 1 0 127 := by decide +kernel
theorem ps4 : (6375 / 10000 : ℚ) < ps (32 / 3) (16 / 3) 127 := by decide +kernel
theorem ps5 : (46631 / 100000 : ℚ) < ps (32 / 3) (32 / 3) 127 := by decide +kernel
theorem ps6 : (983 / 10000 : ℚ) < ps (32 / 9) (16 / 3) 127 := by decide +kernel

/-- The numerical bounds of Theorem 1. -/
theorem constants_lt : c3 < 1.6015 ∧ c4 < 1.8923 ∧ c5 < 0.9801 ∧ c6 < 0.1894 := by
  have hp := p_bounds
  have hs := sqrt_three_lt
  have e3 : (758237 / 10000000 : ℝ) < ((ps 1 0 127 : ℚ) : ℝ) := by 
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 ps3
  have e4 : (6375 / 10000 : ℝ) < ((ps (32 / 3) (16 / 3) 127 : ℚ) : ℝ) := by 
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 ps4
  have e5 : (46631 / 100000 : ℝ) < ((ps (32 / 3) (32 / 3) 127 : ℚ) : ℝ) := by 
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 ps5
  have e6 : (983 / 10000 : ℝ) < ((ps (32 / 9) (16 / 3) 127 : ℚ) : ℝ) := by 
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 ps6
  have b3 := e3.trans_le (ps_le (u := 1) (v := 0) (by norm_num) (by norm_num) 127)
  have b4 := e4.trans_le (ps_le (u := 32 / 3) (v := 16 / 3) (by norm_num) (by norm_num) 127)
  have b5 := e5.trans_le (ps_le (u := 32 / 3) (v := 32 / 3) (by norm_num) (by norm_num) 127)
  have b6 := e6.trans_le (ps_le (u := 32 / 9) (v := 16 / 3) (by norm_num) (by norm_num) 127)
  push_cast at b3 b4 b5 b6
  have key : ∀ {x y : ℝ}, 0 < y → y < x → 0.303963550 * y < p * x := fun hy h =>
    mul_lt_mul'' hp h (by norm_num) hy.le
  rw [c4, c5, c3_eq, c6_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key (x := 259 / 648 + 32 / 9 * beta) (y := 259 / 648 + 32 / 9 * (758237 / 10000000))
      (by norm_num) (by linarith)
    linarith
  · have := key (x := 2 * (259 / 648) + 260869 / 793800 + (32 / 3 * beta - 16 / 3 * gamma))
      (y := 2 * (259 / 648) + 260869 / 793800 + 6375 / 10000) (by norm_num) (by linarith)
    linarith
  · have := key (x := 259 / 648 + 2 * (260869 / 793800) + (32 / 3 * beta - 32 / 3 * gamma))
      (y := 259 / 648 + 2 * (260869 / 793800) + 46631 / 100000) (by norm_num) (by linarith)
    linarith
  · have := key (x := 260869 / 793800 + (32 / 9 * beta - 16 / 3 * gamma))
      (y := 260869 / 793800 + 983 / 10000) (by norm_num) (by linarith)
    linarith

end KHoles
