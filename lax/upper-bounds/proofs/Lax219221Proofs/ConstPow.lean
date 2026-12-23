import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221Proofs.Coeffs
import Lax219221Proofs.Series

/-!
# The powers of two in Section 8
-/

namespace Lax219221Proofs

open Lax219221.Signatures
open Lax219221.PowersOfTwo (B)
open Finset Polynomial

theorem coeff_leaf (μ : ℕ) : ((1 + X) * (B μ - 1)).coeff 1 = (2 : ℚ) ^ μ ∧
    ((1 + X) * (B μ - 1)).coeff 4 = (2 : ℚ) ^ μ - μ - 1 := by
  have : (1 + X) * (B μ - 1) = C ((2 : ℚ) ^ μ) * X ^ 1 +
      C ((2 : ℚ) ^ μ + ((2 : ℚ) ^ (μ + 1) - μ - 2)) * X ^ 2 +
      C ((2 : ℚ) ^ (μ + 1) - μ - 2 + ((2 : ℚ) ^ μ - μ - 1)) * X ^ 3 +
      C ((2 : ℚ) ^ μ - μ - 1) * X ^ 4 := by
    rw [B, C_add (a := (2 : ℚ) ^ μ), C_add (a := (2 : ℚ) ^ (μ + 1) - μ - 2)]; ring
  rw [this]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  norm_num

/-- The coefficient of `q^k` in `E_{2^(n+1)}`. -/
noncomputable def cp (K : Kind) (k n : ℕ) : ℝ := (((Epow K n).coeff k : ℚ) : ℝ)

theorem cp_succ (K : Kind) (k n : ℕ) : cp K k (n + 1) = cp K.next k n +
    (((1 / 2 : ℚ) ^ (n + 1) * ((1 + X) * (leaf K (n + 1) - 1)).coeff k : ℚ) : ℝ) := by
  rw [cp, cp, Epow, Polynomial.coeff_add, Polynomial.coeff_C_mul]; push_cast; rfl

theorem two_half (n : ℕ) : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num

theorem cp_G_one (n : ℕ) : cp .G 1 (n + 1) = cp .F 1 n + 1 := by
  rw [cp_succ, leaf, if_neg (by simp), (coeff_leaf _).1]
  push_cast; rw [two_half]; rfl

theorem cp_F_one (n : ℕ) : cp .F 1 (n + 1) = cp .G 1 n + (1 / 2 + if n = 0 then 1 / 2 else 0) := by
  rw [cp_succ, leaf]
  cases n with
  | zero => rw [if_neg (by simp), (coeff_leaf _).1]; norm_num [Kind.next]
  | succ n =>
    rw [if_pos ⟨rfl, by omega⟩, (coeff_leaf _).1, Nat.add_sub_cancel]
    push_cast
    rw [pow_succ (1 / 2 : ℝ), mul_right_comm, two_half]; norm_num [Kind.next]

theorem cp_G_four (n : ℕ) :
    cp .G 4 (n + 1) = cp .F 4 n + (1 - (n + 2) * (1 / 2) ^ (n + 1)) := by
  rw [cp_succ, leaf, if_neg (by simp), (coeff_leaf _).2]
  push_cast
  have := two_half (n + 1)
  simp only [Kind.next]
  linear_combination this

theorem cp_F_four (n : ℕ) :
    cp .F 4 (n + 1) = cp .G 4 n + (1 / 2 - (n + 1) * (1 / 2) ^ (n + 1)) := by
  rw [cp_succ, leaf]
  cases n with
  | zero => rw [if_neg (by simp), (coeff_leaf _).2]; norm_num [Kind.next]
  | succ n =>
    rw [if_pos ⟨rfl, by omega⟩, (coeff_leaf _).2, Nat.add_sub_cancel]
    push_cast
    have := two_half (n + 1)
    simp only [Kind.next, pow_succ (1 / 2 : ℝ) (n + 1)]
    linear_combination (1 / 2 : ℝ) * this

theorem cp_zero (K : Kind) : cp K 1 0 = 1 ∧ cp K 4 0 = 0 := by
  unfold cp Epow
  simp [Polynomial.coeff_one, Polynomial.coeff_X]

theorem mul_half_le (n : ℕ) : ((n : ℝ) + 2) * (1 / 2) ^ (n + 1) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    rw [pow_succ]; push_cast; nlinarith

theorem cp_bd_one (n : ℕ) : (0 ≤ cp .F 1 n ∧ cp .F 1 n ≤ n + 1) ∧
    (0 ≤ cp .G 1 n ∧ cp .G 1 n ≤ n + 1) := by
  induction n with
  | zero => simp [cp_zero]
  | succ n ih =>
    obtain ⟨⟨a, b⟩, c, d⟩ := ih
    rw [cp_F_one, cp_G_one]
    push_cast
    split_ifs <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem cp_bd_four (n : ℕ) : (0 ≤ cp .F 4 n ∧ cp .F 4 n ≤ n + 1) ∧
    (0 ≤ cp .G 4 n ∧ cp .G 4 n ≤ n + 1) := by
  induction n with
  | zero => simp [cp_zero]
  | succ n ih =>
    obtain ⟨⟨a, b⟩, c, d⟩ := ih
    rw [cp_F_four, cp_G_four]
    have h1 := mul_half_le n
    have h2 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    have h3 : (0 : ℝ) ≤ n := by positivity
    have h4 : 0 ≤ (n : ℝ) * (1 / 2) ^ (n + 1) := by positivity
    have h5 : ((n : ℝ) + 1) * (1 / 2) ^ (n + 1) ≤ 1 / 2 := by
      cases n with
      | zero => norm_num
      | succ m =>
        have := mul_half_le m
        rw [pow_succ]; push_cast; nlinarith
    push_cast
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem geo4 : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 2)) (1 / 12) := by
  have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 16)
  convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  · funext n; rw [pow_add]; ring
  · norm_num

theorem geo8 : HasSum (fun n : ℕ => (1 / 8 : ℝ) ^ n) (8 / 7) := by
  have := hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl)); norm_num

theorem geo8' : HasSum (fun n : ℕ => (n : ℝ) * (1 / 8 : ℝ) ^ n) (8 / 49) := by
  have := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 8) (by norm_num)
  convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl)); norm_num

theorem half_quarter (n : ℕ) :
    (1 / 2 : ℝ) ^ (n + 1) * (1 / 4) ^ (n + 2) = 1 / 32 * (1 / 8) ^ n := by
  rw [pow_add, pow_add, show (1 / 8 : ℝ) = 1 / 2 * (1 / 4) by norm_num, mul_pow]; ring

/-- The powers of two, coefficient of `q`. -/
theorem sum_pow_one : HasSum
    (fun n => (7 / 9 * cp .F 1 n + 2 / 9 * cp .G 1 n) * (1 / 4) ^ (n + 1)) (47 / 108) := by
  have h1 : HasSum (fun n : ℕ => (1 / 2 + if n = 0 then 1 / 2 else 0) * (1 / 4 : ℝ) ^ (n + 2))
      (1 / 2 * (1 / 12) + 1 / 32) := by
    convert (geo4.mul_left (1 / 2)).add (hasSum_ite_eq 0 (1 / 32 : ℝ)) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
    funext n
    by_cases h : n = 0
    · subst h; norm_num
    · simp [h]
  have h2 : HasSum (fun n : ℕ => (1 : ℝ) * (1 / 4 : ℝ) ^ (n + 2)) (1 / 12) := by
    simpa only [one_mul] using geo4
  have := sum_pow (a := cp .F 1) (b := cp .G 1) cp_F_one cp_G_one (fun n => by
    obtain ⟨⟨a, b⟩, c, d⟩ := cp_bd_one n
    rw [abs_of_nonneg a, abs_of_nonneg c]; exact ⟨b, d⟩) h1 h2
  convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  rw [(cp_zero _).1, (cp_zero _).1]; norm_num

/-- The powers of two, coefficient of `q⁴`. -/
theorem sum_pow_four : HasSum
    (fun n => (7 / 9 * cp .F 4 n + 2 / 9 * cp .G 4 n) * (1 / 4) ^ (n + 1)) (5 / 1323) := by
  have h1 : HasSum (fun n : ℕ => (1 / 2 - (n + 1) * (1 / 2) ^ (n + 1)) * (1 / 4 : ℝ) ^ (n + 2))
      (1 / 2 * (1 / 12) - 1 / 32 * (8 / 49 + 8 / 7)) := by
    convert (geo4.mul_left (1 / 2)).sub ((geo8'.add geo8).mul_left (1 / 32)) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
    funext n
    linear_combination (-(n : ℝ) - 1) * half_quarter n
  have h2 : HasSum (fun n : ℕ => (1 - (n + 2) * (1 / 2) ^ (n + 1)) * (1 / 4 : ℝ) ^ (n + 2))
      (1 / 12 - 1 / 32 * (8 / 49 + 2 * (8 / 7))) := by
    convert geo4.sub ((geo8'.add (geo8.mul_left 2)).mul_left (1 / 32)) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
    funext n
    linear_combination (-(n : ℝ) - 2) * half_quarter n
  have := sum_pow (a := cp .F 4) (b := cp .G 4) cp_F_four cp_G_four (fun n => by
    obtain ⟨⟨a, b⟩, c, d⟩ := cp_bd_four n
    rw [abs_of_nonneg a, abs_of_nonneg c]; exact ⟨b, d⟩) h1 h2
  convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  rw [(cp_zero _).2, (cp_zero _).2]; norm_num

end Lax219221Proofs
