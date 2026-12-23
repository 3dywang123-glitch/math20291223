import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The sums over `t` in Section 8

In the paper `t` is written as `2^e z` with `z` odd. Here the sums over `e` are avoided:
the relations between `E_{2t}` and `E_t` give two linear equations for the two sums.
-/

namespace Lax219221Proofs

open Finset

/-- `t` is neither `0` nor a power of two. -/
def NP (t : ℕ) : Prop := t ≠ 0 ∧ ∀ e : ℕ, t ≠ 2 ^ e

theorem NP.double {s : ℕ} : NP (2 * s) ↔ NP s := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, fun e he => h2 (e + 1) (by rw [he]; ring)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun e he => ?_⟩
    cases e with
    | zero => omega
    | succ e => exact h2 e (by rw [pow_succ] at he; omega)

theorem NP.odd {k : ℕ} : NP (2 * k + 1) ↔ k ≠ 0 := by
  constructor
  · rintro ⟨-, h⟩ rfl; exact h 0 rfl
  · refine fun h => ⟨by omega, fun e he => ?_⟩
    cases e with
    | zero => simp at he; omega
    | succ e => rw [pow_succ] at he; omega

open Classical in
/-- The part of the sum which belongs to `t` other than powers of two. -/
noncomputable def npart (F : ℕ → ℝ) (t : ℕ) : ℝ := if NP t then F t / (t : ℝ) ^ 2 else 0

theorem summable_npart {F : ℕ → ℝ} {c : ℝ} (h : ∀ t, NP t → |F t| ≤ c) : Summable (npart F) := by
  have h1 : Summable fun t : ℕ => |c| * (1 / (t : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
  refine Summable.of_norm_bounded h1 fun t => ?_
  rw [npart, Real.norm_eq_abs]
  split_ifs with ht
  · rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (t : ℝ) ^ 2 by positivity), mul_one_div]
    exact div_le_div_of_nonneg_right ((h t ht).trans (le_abs_self c)) (by positivity)
  · rw [abs_zero]; positivity

theorem npart_two_mul (F : ℕ → ℝ) (s : ℕ) :
    npart F (2 * s) = 1 / 4 * npart (fun s => F (2 * s)) s := by
  by_cases h : NP s
  · have h' := NP.double.2 h
    simp only [npart, h, h', if_true]; push_cast; ring
  · have h' : ¬NP (2 * s) := fun h' => h (NP.double.1 h')
    simp only [npart, h, h', if_false, mul_zero]

theorem npart_odd (F : ℕ → ℝ) (k : ℕ) :
    npart F (2 * (k + 1) + 1) = F (2 * k + 3) / ((2 * k + 3 : ℕ) : ℝ) ^ 2 := by
  have h : NP (2 * (k + 1) + 1) := NP.odd.2 (by omega)
  rw [npart, if_pos h]
  congr 2

theorem npart_one (F : ℕ → ℝ) : npart F 1 = 0 := by
  have h : ¬NP 1 := fun h => h.2 0 rfl
  rw [npart, if_neg h]

/-- Splitting into even and odd `t`. -/
theorem tsum_npart {F : ℕ → ℝ} {c : ℝ} (h : ∀ t, NP t → |F t| ≤ c) :
    ∑' t, npart F t = 1 / 4 * ∑' s, npart (fun s => F (2 * s)) s +
      ∑' k : ℕ, F (2 * k + 3) / ((2 * k + 3 : ℕ) : ℝ) ^ 2 := by
  have hs := summable_npart h
  have he : Summable fun k => npart F (2 * k) :=
    hs.comp_injective fun a b h => by simpa using h
  have ho : Summable fun k => npart F (2 * k + 1) :=
    hs.comp_injective fun a b h => by simpa using h
  rw [← tsum_even_add_odd he ho, ho.tsum_eq_zero_add]
  simp only [npart_two_mul, npart_odd, tsum_mul_left]
  rw [show 2 * 0 + 1 = 1 by norm_num, npart_one, zero_add]

theorem summable_odd {F : ℕ → ℝ} {c : ℝ} (h : ∀ t, NP t → |F t| ≤ c) :
    Summable fun k : ℕ => F (2 * k + 3) / ((2 * k + 3 : ℕ) : ℝ) ^ 2 := by
  have : Summable fun k => npart F (2 * (k + 1) + 1) :=
    (summable_npart h).comp_injective (i := fun k => 2 * (k + 1) + 1)
      fun a b h => by simpa using h
  simpa only [npart_odd] using this

open Classical in
/-- Formula (19) of the paper, with the correction for `t = 6`. -/
theorem sum_np {F G : ℕ → ℝ} {c d : ℝ} (hbF : ∀ t, NP t → |F t| ≤ c) (hbG : ∀ t, NP t → |G t| ≤ c)
    (hG : ∀ s, NP s → G (2 * s) = F s) (hF : ∀ s, NP s → s ≠ 3 → F (2 * s) = G s)
    (h6 : F 6 = G 3 + d) :
    HasSum (fun t => 7 / 9 * npart F t + 2 / 9 * npart G t)
      (8 / 9 * ∑' k : ℕ, F (2 * k + 3) / ((2 * k + 3 : ℕ) : ℝ) ^ 2 +
        4 / 9 * ∑' k : ℕ, G (2 * k + 3) / ((2 * k + 3 : ℕ) : ℝ) ^ 2 + 2 / 81 * d) := by
  have e1 : (npart fun s => G (2 * s)) = npart F := by
    funext s; unfold npart
    by_cases h : NP s
    · simp only [hG s h]
    · simp [h]
  have e2 : (npart fun s => F (2 * s)) = fun s => npart G s + if s = 3 then d / 9 else 0 := by
    funext s; unfold npart
    have h3 : NP 3 := (NP.odd (k := 1)).2 one_ne_zero
    by_cases h : NP s
    · by_cases hs : s = 3
      · subst hs
        simp only [h3, if_true, h6]; push_cast; ring
      · simp only [hF s h hs, h, hs, if_true, if_false, add_zero]
    · have hs : s ≠ 3 := fun hs => h (hs ▸ h3)
      simp [h, hs]
  have h1 := tsum_npart hbF
  have h2 := tsum_npart hbG
  rw [e1] at h2
  rw [e2, (summable_npart hbG).tsum_add (summable_of_ne_finset_zero (s := {3}) (by
    intro b hb; simp at hb; simp [hb])), tsum_ite_eq] at h1
  have h3 := ((summable_npart hbF).hasSum.mul_left (7 / 9)).add
    ((summable_npart hbG).hasSum.mul_left (2 / 9))
  convert h3 using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  linarith

/-- The sum over the powers of two. -/
theorem sum_pow {a b r r' : ℕ → ℝ} {R R' : ℝ} (ha : ∀ n, a (n + 1) = b n + r n)
    (hb : ∀ n, b (n + 1) = a n + r' n) (hab : ∀ n : ℕ, |a n| ≤ n + 1 ∧ |b n| ≤ n + 1)
    (hr : HasSum (fun n => r n * (1 / 4) ^ (n + 2)) R)
    (hr' : HasSum (fun n => r' n * (1 / 4) ^ (n + 2)) R') :
    HasSum (fun n => (7 / 9 * a n + 2 / 9 * b n) * (1 / 4) ^ (n + 1))
      (8 / 9 * (a 0 / 4 + R) + 4 / 9 * (b 0 / 4 + R')) := by
  have h1 : Summable fun n : ℕ => ((n : ℝ) + 1) * (1 / 4) ^ (n + 1) := by
    have h2 : Summable fun n : ℕ => (n : ℝ) * (1 / 4) ^ n :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 4) (by norm_num)).summable
    have h3 := (summable_nat_add_iff 1).2 h2
    simpa using h3
  have sa : Summable fun n => a n * (1 / 4 : ℝ) ^ (n + 1) := by
    refine Summable.of_norm_bounded h1 fun n => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hab n).1 (by positivity)
  have sb : Summable fun n => b n * (1 / 4 : ℝ) ^ (n + 1) := by
    refine Summable.of_norm_bounded h1 fun n => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hab n).2 (by positivity)
  have ea : ∑' n, a n * (1 / 4 : ℝ) ^ (n + 1) =
      a 0 / 4 + (1 / 4 * ∑' n, b n * (1 / 4 : ℝ) ^ (n + 1) + R) := by
    rw [sa.tsum_eq_zero_add]
    have : (fun n => a (n + 1) * (1 / 4 : ℝ) ^ (n + 1 + 1)) =
        fun n => 1 / 4 * (b n * (1 / 4 : ℝ) ^ (n + 1)) + r n * (1 / 4) ^ (n + 2) := by
      funext n; rw [ha]; ring
    rw [this, ((sb.hasSum.mul_left (1 / 4)).add hr).tsum_eq]
    ring
  have eb : ∑' n, b n * (1 / 4 : ℝ) ^ (n + 1) =
      b 0 / 4 + (1 / 4 * ∑' n, a n * (1 / 4 : ℝ) ^ (n + 1) + R') := by
    rw [sb.tsum_eq_zero_add]
    have : (fun n => b (n + 1) * (1 / 4 : ℝ) ^ (n + 1 + 1)) =
        fun n => 1 / 4 * (a n * (1 / 4 : ℝ) ^ (n + 1)) + r' n * (1 / 4) ^ (n + 2) := by
      funext n; rw [hb]; ring
    rw [this, ((sa.hasSum.mul_left (1 / 4)).add hr').tsum_eq]
    ring
  have h3 := (sa.hasSum.mul_left (7 / 9)).add (sb.hasSum.mul_left (2 / 9))
  convert h3 using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  · funext n; ring
  · linarith

end Lax219221Proofs
