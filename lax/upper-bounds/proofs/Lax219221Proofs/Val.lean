import Lax219221.HoleNumbers
import Lax219221Proofs.Split
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The decomposition `a = 2^r (2 n + 1)`
-/

namespace Lax219221Proofs

open Lax219221.HoleNumbers (h)

/-- The exponent `r` in `a = 2^r (2 n + 1)`. -/
def vr (a : ℕ) : ℕ := a.factorization 2

/-- The number `n` in `a = 2^r (2 n + 1)`. -/
def vn (a : ℕ) : ℕ := a / 2 ^ (vr a + 1)

theorem vr_mul (r n : ℕ) : vr (2 ^ r * (2 * n + 1)) = r := by
  unfold vr
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]

theorem vn_mul (r n : ℕ) : vn (2 ^ r * (2 * n + 1)) = n := by
  unfold vn
  rw [vr_mul, pow_succ, Nat.mul_div_mul_left _ _ (by positivity)]
  omega

theorem v_spec {a : ℕ} (h : 0 < a) : a = 2 ^ vr a * (2 * vn a + 1) := by
  obtain ⟨r, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd (n := a) (by omega)
  obtain ⟨n, rfl⟩ := hm
  rw [e, vr_mul, vn_mul]

theorem v_spec' {a : ℤ} (h : 0 < a) : a = 2 ^ vr a.toNat * (2 * (vn a.toNat : ℤ) + 1) := by
  have h1 := v_spec (a := a.toNat) (by omega)
  have h2 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h.le
  generalize vr a.toNat = r at *
  generalize vn a.toNat = n at *
  rw [← h2, h1]; push_cast; rfl

theorem vr_odd {a : ℕ} (h : a % 2 = 1) : vr a = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega)

theorem vr_even {a : ℕ} (h : a % 2 = 0) (h0 : 0 < a) : 1 ≤ vr a :=
  (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1 (by omega)

/-- `2^(r+1)` divides `a - 2^r`. -/
theorem vr_eq_iff {a r : ℕ} : a % 2 ^ (r + 1) = 2 ^ r ↔ 0 < a ∧ vr a = r := by
  constructor
  · intro h
    have h1 := Nat.mod_add_div a (2 ^ (r + 1))
    have h2 : a = 2 ^ r * (2 * (a / 2 ^ (r + 1)) + 1) := by
      rw [h] at h1; conv_lhs => rw [← h1]
      rw [pow_succ]; ring
    constructor
    · rw [h2]; positivity
    · conv_lhs => rw [h2]
      exact vr_mul _ _
  · rintro ⟨h, rfl⟩
    have h1 := v_spec h
    have h2 : a = 2 ^ vr a + 2 ^ (vr a + 1) * vn a := by
      conv_lhs => rw [h1]
      rw [pow_succ]; ring
    conv_lhs => enter [1]; rw [h2]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos (vr a); omega)

theorem pow_vr_le {a : ℕ} (h : 0 < a) : 2 ^ vr a ≤ a := by
  conv_rhs => rw [v_spec h]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem pow_dvd_iff {a r : ℕ} (h : 0 < a) : 2 ^ r ∣ a ↔ r ≤ vr a :=
  Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)

end Lax219221Proofs
