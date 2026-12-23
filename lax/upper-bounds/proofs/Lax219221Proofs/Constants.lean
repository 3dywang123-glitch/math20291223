import Lax219221.Constants
import Lax219221.Signatures
import Lax219221Proofs.Coeffs
import Lax219221Proofs.Series

/-!
# The sums over `t` for triangles and hexagons (Section 8)
-/

namespace Lax219221Proofs

open Lax219221.Signatures
open Lax219221.Constants (beta gamma c)
open Finset Polynomial

/-- The odd numbers `z ≥ 3`. -/
abbrev odd (k : ℕ) : ℕ := 2 * k + 3

/-- `∑ 1 / z²` over the odd `z ≥ 3`. -/
noncomputable def alpha : ℝ := ∑' k, 1 / (odd k : ℝ) ^ 2

/-- `∑ 1 / z²` over the `z ≥ 3` with `z ≡ ±1 (mod 12)`. -/
noncomputable def chi : ℝ := ∑' k, ((iota (odd k) : ℚ) : ℝ) / (odd k : ℝ) ^ 2

/-- The coefficient of `q^k` in `E_t`, as a real number. -/
noncomputable def cf (K : Kind) (k t : ℕ) : ℝ := (((Avg K t).coeff k : ℚ) : ℝ)

theorem half_pow_bd (z : ℕ) : 0 ≤ (1 / 2 : ℚ) ^ Nat.log 2 z ∧ (1 / 2 : ℚ) ^ Nat.log 2 z ≤ 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem iota_bd (z : ℕ) : 0 ≤ iota z ∧ iota z ≤ 1 := by
  unfold iota; split_ifs <;> norm_num

/-- The coefficients are bounded if `t` is not a power of two. -/
theorem coeff_bd (t : ℕ) (h : NP t) (K : Kind) (hK : K ≠ .H) :
    (0 ≤ (Avg K t).coeff 1 ∧ (Avg K t).coeff 1 ≤ 4) ∧
    (0 ≤ (Avg K t).coeff 4 ∧ (Avg K t).coeff 4 ≤ 4) := by
  induction t using Nat.strong_induction_on generalizing K with
  | _ t ih =>
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · have hs := NP.double.1 h
      cases K with
      | H => exact absurd rfl hK
      | G => rw [G_even (Nat.pos_of_ne_zero hs.1) hs.2]; exact ih s (by have := hs.1; omega) hs .F (by simp)
      | F =>
        by_cases h3 : s = 3
        · subst h3; rw [show 2 * 3 = 6 by norm_num, F_six.1, F_six.2]; norm_num
        · rw [F_even (Nat.pos_of_ne_zero hs.1) h3 hs.2]
          exact ih s (by have := hs.1; omega) hs .G (by simp)
    · have hs := NP.odd.1 h
      obtain ⟨h1, h2⟩ := half_pow_bd (2 * s + 1)
      obtain ⟨h3, h4⟩ := iota_bd (2 * s + 1)
      cases K with
      | H => exact absurd rfl hK
      | G =>
        obtain ⟨e1, e2⟩ := G_odd (z := 2 * s + 1) (by omega) (by omega)
        rw [e1, e2]
        refine ⟨⟨by linarith, by linarith⟩, ⟨by positivity, by nlinarith⟩⟩
      | F =>
        rcases (by omega : s = 1 ∨ s = 2 ∨ 3 ≤ s) with rfl | rfl | hs3
        · rw [show 2 * 1 + 1 = 3 by norm_num, F_three.1, F_three.2]; norm_num
        · rw [show 2 * 2 + 1 = 5 by norm_num, F_five.1, F_five.2]; norm_num
        · obtain ⟨e1, e2⟩ := F_odd (z := 2 * s + 1) (by omega) (by omega)
          rw [e1, e2]
          refine ⟨⟨by linarith, by linarith⟩, ⟨by positivity, by nlinarith⟩⟩

theorem cf_bd (K : Kind) (hK : K ≠ .H) (k : ℕ) (hk : k = 1 ∨ k = 4) (t : ℕ) (h : NP t) :
    |cf K k t| ≤ 4 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := coeff_bd t h K hK
  rw [cf, abs_le]
  rcases hk with rfl | rfl
  · exact ⟨by have : (0 : ℝ) ≤ (((Avg K t).coeff 1 : ℚ) : ℝ) := by exact_mod_cast a
              linarith, by exact_mod_cast b⟩
  · exact ⟨by have : (0 : ℝ) ≤ (((Avg K t).coeff 4 : ℚ) : ℝ) := by exact_mod_cast c
              linarith, by exact_mod_cast d⟩

/-- The contribution of all `t` except powers of two. -/
theorem sum_other (k : ℕ) (hk : k = 1 ∨ k = 4) (d : ℝ) (h6 : cf .F k 6 = cf .G k 3 + d) :
    HasSum (fun t => 7 / 9 * npart (cf .F k) t + 2 / 9 * npart (cf .G k) t)
      (8 / 9 * ∑' j : ℕ, cf .F k (odd j) / (odd j : ℝ) ^ 2 +
        4 / 9 * ∑' j : ℕ, cf .G k (odd j) / (odd j : ℝ) ^ 2 + 2 / 81 * d) :=
  sum_np (cf_bd .F (by simp) k hk) (cf_bd .G (by simp) k hk)
    (fun s hs => by rw [cf, cf, G_even (Nat.pos_of_ne_zero hs.1) hs.2])
    (fun s hs h3 => by rw [cf, cf, F_even (Nat.pos_of_ne_zero hs.1) h3 hs.2]) h6

theorem summable_odd_bdd {f : ℕ → ℝ} {c : ℝ} (h : ∀ z, |f z| ≤ c) :
    Summable fun k : ℕ => f (odd k) / (odd k : ℝ) ^ 2 := by
  have := summable_odd (F := f) (c := c) fun t _ => h t
  simpa using this

theorem abs_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : |x ^ n| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ h0 h1

theorem hasSum_alpha : HasSum (fun k => 1 / (odd k : ℝ) ^ 2) alpha :=
  (summable_odd_bdd (f := fun _ => 1) (c := 1) (by simp)).hasSum

theorem hasSum_beta : HasSum (fun k => (1 / 2 : ℝ) ^ Nat.log 2 (odd k) / (odd k : ℝ) ^ 2) beta :=
  (summable_odd_bdd (f := fun z => (1 / 2 : ℝ) ^ Nat.log 2 z) (c := 1)
    fun z => abs_pow_le (by norm_num) (by norm_num) _).hasSum

theorem hasSum_gamma : HasSum (fun k => (1 / 4 : ℝ) ^ Nat.log 2 (odd k) / (odd k : ℝ) ^ 2) gamma :=
  (summable_odd_bdd (f := fun z => (1 / 4 : ℝ) ^ Nat.log 2 z) (c := 1)
    fun z => abs_pow_le (by norm_num) (by norm_num) _).hasSum

theorem hasSum_chi : HasSum (fun k => ((iota (odd k) : ℚ) : ℝ) / (odd k : ℝ) ^ 2) chi := by
  refine (summable_odd_bdd (f := fun z => ((iota z : ℚ) : ℝ)) (c := 1) fun z => ?_).hasSum
  unfold iota; split_ifs <;> simp

theorem quarter_pow (w : ℕ) : ((1 / 2 : ℝ) ^ w) ^ 2 = (1 / 4) ^ w := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem F_odd_one (k : ℕ) : cf .F 1 (odd k) =
    3 - 2 * (1 / 2 : ℝ) ^ Nat.log 2 (odd k) + 1 / 2 * ((iota (odd k) : ℚ) : ℝ) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h
  · have h : Nat.log 2 3 = 1 := by decide
    norm_num [cf, odd, F_three.1, h, iota]
  · have h : Nat.log 2 5 = 2 := by decide
    norm_num [cf, odd, F_five.1, h, iota]
  · rw [cf, (F_odd (z := odd k) (by unfold odd; omega) (by unfold odd; omega)).1]; push_cast; rfl

theorem F_odd_four (k : ℕ) : cf .F 4 (odd k) =
    1 / 4 - 2 * (1 / 2 : ℝ) ^ Nat.log 2 (odd k) + 4 * (1 / 4 : ℝ) ^ Nat.log 2 (odd k) +
      1 / 4 * ((iota (odd k) : ℚ) : ℝ) + ((if k = 0 then -1 / 4 else 0) +
        if k = 1 then 1 / 4 else 0) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h
  · have h : Nat.log 2 3 = 1 := by decide
    norm_num [cf, odd, F_three.2, h, iota]
  · have h : Nat.log 2 5 = 2 := by decide
    norm_num [cf, odd, F_five.2, h, iota]
  · rw [cf, (F_odd (z := odd k) (by unfold odd; omega) (by unfold odd; omega)).2, ← quarter_pow]
    simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, if_false]
    push_cast; ring

theorem G_odd_one (k : ℕ) : cf .G 1 (odd k) = 4 - 4 * (1 / 2 : ℝ) ^ Nat.log 2 (odd k) := by
  rw [cf, (G_odd (z := odd k) (by unfold odd; omega) (by unfold odd; omega)).1]; push_cast; rfl

theorem G_odd_four (k : ℕ) : cf .G 4 (odd k) =
    1 - 4 * (1 / 2 : ℝ) ^ Nat.log 2 (odd k) + 4 * (1 / 4 : ℝ) ^ Nat.log 2 (odd k) := by
  rw [cf, (G_odd (z := odd k) (by unfold odd; omega) (by unfold odd; omega)).2, ← quarter_pow]; push_cast; ring

theorem tsum_F_one : ∑' j : ℕ, cf .F 1 (odd j) / (odd j : ℝ) ^ 2 =
    3 * alpha - 2 * beta + 1 / 2 * chi := by
  refine HasSum.tsum_eq ?_
  convert ((hasSum_alpha.mul_left 3).sub (hasSum_beta.mul_left 2)).add
    (hasSum_chi.mul_left (1 / 2)) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  funext j; rw [F_odd_one]; ring

theorem tsum_G_one : ∑' j : ℕ, cf .G 1 (odd j) / (odd j : ℝ) ^ 2 = 4 * alpha - 4 * beta := by
  refine HasSum.tsum_eq ?_
  convert (hasSum_alpha.mul_left 4).sub (hasSum_beta.mul_left 4) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  funext j; rw [G_odd_one]; ring

theorem tsum_G_four : ∑' j : ℕ, cf .G 4 (odd j) / (odd j : ℝ) ^ 2 =
    alpha - 4 * beta + 4 * gamma := by
  refine HasSum.tsum_eq ?_
  convert (hasSum_alpha.sub (hasSum_beta.mul_left 4)).add (hasSum_gamma.mul_left 4) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  funext j; rw [G_odd_four]; ring

theorem tsum_F_four : ∑' j : ℕ, cf .F 4 (odd j) / (odd j : ℝ) ^ 2 =
    1 / 4 * alpha - 2 * beta + 4 * gamma + 1 / 4 * chi + (-1 / 36 + 1 / 100) := by
  refine HasSum.tsum_eq ?_
  have h0 := (hasSum_ite_eq 0 (-1 / 36 : ℝ)).add (hasSum_ite_eq 1 (1 / 100 : ℝ))
  convert ((((hasSum_alpha.mul_left (1 / 4)).sub (hasSum_beta.mul_left 2)).add
    (hasSum_gamma.mul_left 4)).add (hasSum_chi.mul_left (1 / 4))).add h0 using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  funext j; rw [F_odd_four]
  have : (if j = 0 then -1 / 36 else 0) + (if j = 1 then 1 / 100 else 0) =
      ((if j = 0 then -1 / 4 else 0) + if j = 1 then 1 / 4 else 0) / (odd j : ℝ) ^ 2 := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | h
    · norm_num [odd]
    · norm_num [odd]
    · simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  rw [this]; ring

/-- All `t` except powers of two, coefficient of `q`. -/
theorem sum_other_one :
    HasSum (fun t => 7 / 9 * npart (cf .F 1) t + 2 / 9 * npart (cf .G 1) t)
      (1 / 81 + 40 / 9 * alpha - 32 / 9 * beta + 4 / 9 * chi) := by
  have h := sum_other 1 (Or.inl rfl) (1 / 2) (by
    rw [cf, cf, F_six.1, F_G_three.1]; norm_num)
  rw [tsum_F_one, tsum_G_one] at h
  convert h using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl)); ring

/-- All `t` except powers of two, coefficient of `q⁴`. -/
theorem sum_other_four :
    HasSum (fun t => 7 / 9 * npart (cf .F 4) t + 2 / 9 * npart (cf .G 4) t)
      (-32 / 2025 + 2 / 3 * alpha - 32 / 9 * beta + 16 / 3 * gamma + 2 / 9 * chi) := by
  have h := sum_other 4 (Or.inr rfl) 0 (by
    rw [cf, cf, F_six.2, F_G_three.2]; norm_num)
  rw [tsum_F_four, tsum_G_four] at h
  convert h using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl)); ring

end Lax219221Proofs
