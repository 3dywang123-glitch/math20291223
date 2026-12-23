import Lax219221Proofs.Constants
import Mathlib.NumberTheory.ZetaValues

/-!
# The sums `α` and `χ`
-/

namespace Lax219221Proofs

open Real

theorem bernoulli_two_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x = x ^ 2 - x + 1 / 6 := by
  have h : bernoulli 1 = -1 / 2 := by rw [bernoulli_one]
  simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_two, h, Nat.choose]
  ring

/-- `∑ cos(2 π n x) / n² = π² (x² - x + 1/6)`. -/
theorem hasSum_cos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * cos (2 * π * n * x)) (π ^ 2 * (x ^ 2 - x + 1 / 6)) := by
  have := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero ⟨h0, h1⟩
  rw [bernoulli_two_eval] at this
  convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  rw [show Nat.factorial (2 * 1) = 2 from rfl]
  push_cast
  ring

theorem hasSum_zeta : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two

/-- A sum over all odd numbers, starting with `1`, in terms of the sum over all numbers. -/
theorem odd_sum {f : ℕ → ℝ} {s : ℝ} (h : HasSum f s) (h0 : ∀ k, f (2 * k) = 0) :
    HasSum (fun k => f (odd k)) (s - f 1) := by
  have ho : Summable fun k => f (2 * k + 1) := h.summable.comp_injective fun a b h => by simpa using h
  have h1 := tsum_even_add_odd (f := f) (by simp only [h0]; exact summable_zero) ho
  simp only [h0, tsum_zero, zero_add, h.tsum_eq] at h1
  have h2 := ho.tsum_eq_zero_add
  rw [h1] at h2
  have h3 := ((summable_nat_add_iff 1).2 ho).hasSum
  convert h3 using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  · funext k; exact congrArg f (by unfold odd; omega)
  · simp at h2
    linarith

theorem alpha_eq : alpha = π ^ 2 / 8 - 1 := by
  -- the sum over the odd numbers
  have he : HasSum (fun n : ℕ => if n % 2 = 1 then 1 / (n : ℝ) ^ 2 else 0) (π ^ 2 / 8) := by
    have h1 := hasSum_cos (x := 1 / 2) (by norm_num) (by norm_num)
    have h2 := (hasSum_zeta.sub h1).mul_left (1 / 2)
    convert h2 using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
    · funext n
      have : cos (2 * π * n * (1 / 2)) = (-1) ^ n := by
        rw [show 2 * π * n * (1 / 2) = n * π by ring, cos_nat_mul_pi]
      rw [this]
      rcases Nat.even_or_odd n with h | h
      · rw [h.neg_one_pow, if_neg (by have := Nat.even_iff.1 h; omega)]; ring
      · rw [h.neg_one_pow, if_pos (Nat.odd_iff.1 h)]; ring
    · ring
  have := odd_sum he (fun k => if_neg (by omega))
  have h3 := hasSum_alpha.unique (by
    convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
    funext k; rw [if_pos (by unfold odd; omega)])
  rw [h3]; norm_num

/-- `cos (π k / 6)`. -/
theorem cos_table (k : ℕ) : cos (π * k / 6) =
    if k % 12 = 0 then 1 else if k % 12 = 1 ∨ k % 12 = 11 then √3 / 2 else
    if k % 12 = 2 ∨ k % 12 = 10 then 1 / 2 else if k % 12 = 3 ∨ k % 12 = 9 then 0 else
    if k % 12 = 4 ∨ k % 12 = 8 then -1 / 2 else if k % 12 = 5 ∨ k % 12 = 7 then -(√3 / 2)
    else -1 := by
  have h : cos (π * k / 6) = cos (π * (k % 12 : ℕ) / 6) := by
    have e : (k : ℝ) = 12 * (k / 12 : ℕ) + (k % 12 : ℕ) := by exact_mod_cast (Nat.div_add_mod k 12).symm
    rw [e, show π * (12 * ((k / 12 : ℕ) : ℝ) + ((k % 12 : ℕ) : ℝ)) / 6 =
      π * ((k % 12 : ℕ) : ℝ) / 6 + ((k / 12 : ℕ) : ℝ) * (2 * π) by ring, cos_add_nat_mul_two_pi]
  have p : ∀ x, cos (π + x) = -cos x := fun x => by rw [add_comm, cos_add_pi]
  have m : ∀ x, cos (π - x) = -cos x := fun x => cos_pi_sub x
  rw [h]
  have hk : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize k % 12 = r at *
  interval_cases r
  · simp
  · rw [show π * ((1 : ℕ) : ℝ) / 6 = π / 6 by push_cast; ring, cos_pi_div_six]; norm_num
  · rw [show π * ((2 : ℕ) : ℝ) / 6 = π / 3 by push_cast; ring, cos_pi_div_three]; norm_num
  · rw [show π * ((3 : ℕ) : ℝ) / 6 = π / 2 by push_cast; ring, cos_pi_div_two]; norm_num
  · rw [show π * ((4 : ℕ) : ℝ) / 6 = π - π / 3 by push_cast; ring, m, cos_pi_div_three]; norm_num
  · rw [show π * ((5 : ℕ) : ℝ) / 6 = π - π / 6 by push_cast; ring, m, cos_pi_div_six]; norm_num
  · rw [show π * ((6 : ℕ) : ℝ) / 6 = π by push_cast; ring, cos_pi]; norm_num
  · rw [show π * ((7 : ℕ) : ℝ) / 6 = π + π / 6 by push_cast; ring, p, cos_pi_div_six]; norm_num
  · rw [show π * ((8 : ℕ) : ℝ) / 6 = π + π / 3 by push_cast; ring, p, cos_pi_div_three]; norm_num
  · rw [show π * ((9 : ℕ) : ℝ) / 6 = π + π / 2 by push_cast; ring, p, cos_pi_div_two]; norm_num
  · rw [show π * ((10 : ℕ) : ℝ) / 6 = 2 * π - π / 3 by push_cast; ring, cos_two_pi_sub,
      cos_pi_div_three]; norm_num
  · rw [show π * ((11 : ℕ) : ℝ) / 6 = 2 * π - π / 6 by push_cast; ring, cos_two_pi_sub,
      cos_pi_div_six]; norm_num

theorem chi_eq : chi = π ^ 2 * (2 + √3) / 36 - 1 := by
  have hs : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have c : ∀ j : ℕ, j ≤ 12 → HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * cos (π * (n * j : ℕ) / 6))
      (π ^ 2 * ((j / 12 : ℝ) ^ 2 - j / 12 + 1 / 6)) := fun j hj => by
    have := hasSum_cos (x := j / 12) (by positivity) (by
      rw [div_le_one (by norm_num)]; exact_mod_cast hj)
    convert this using 3
    congr 1; push_cast; ring
  -- the indicator function of `±1 (mod 12)` as a combination of cosines
  have he : HasSum (fun n : ℕ => ((iota n : ℚ) : ℝ) / (n : ℝ) ^ 2) (π ^ 2 * (2 + √3) / 36) := by
    have h := (((((((c 0 (by norm_num)).sub (c 6 (by norm_num))).mul_left (1 / 12)).add
      ((c 1 (by norm_num)).mul_left (√3 / 12))).add ((c 2 (by norm_num)).mul_left (1 / 12))).add
      ((c 4 (by norm_num)).mul_left (-1 / 12))).add ((c 5 (by norm_num)).mul_left (-√3 / 12))).mul_left 2
    convert h using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
    · funext n
      have key : ((iota n : ℚ) : ℝ) = 2 * (1 / 12 * (cos (π * (n * 0 : ℕ) / 6) -
          cos (π * (n * 6 : ℕ) / 6)) + √3 / 12 * cos (π * (n * 1 : ℕ) / 6) +
          1 / 12 * cos (π * (n * 2 : ℕ) / 6) + -1 / 12 * cos (π * (n * 4 : ℕ) / 6) +
          -√3 / 12 * cos (π * (n * 5 : ℕ) / 6)) := by
        simp only [cos_table, iota]
        have hk : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
        have e : ∀ j, n * j % 12 = (n % 12) * j % 12 := fun j => by simp [Nat.mul_mod]
        simp only [e]
        generalize n % 12 = r at *
        interval_cases r <;> norm_num <;> linarith
      rw [key]; ring
    · push_cast; ring
  have := odd_sum he (fun k => by
    have : iota (2 * k) = 0 := by unfold iota; exact if_neg (by omega)
    rw [this]; simp)
  rw [hasSum_chi.unique this]
  have : iota 1 = 1 := by decide +kernel
  rw [this]; norm_num

end Lax219221Proofs
