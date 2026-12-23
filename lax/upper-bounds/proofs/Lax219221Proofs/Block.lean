import Lax219221.Caps
import Lax219221.OpenPairs
import Lax219221.Position
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221Proofs.Tail
import Lax219221Proofs.Count
import Mathlib.Data.Nat.Log

/-!
# The caps in an interval of `2^μ` consecutive integers
-/

namespace Lax219221Proofs

open Lax219221.Caps Lax219221.OpenPairs Lax219221.Position Lax219221.Signatures
open Lax219221.PowersOfTwo (B)
open Polynomial Finset

variable (K : Kind) (τ : Signature)

/-- The signature `i ↦ τ_l(c + i)`. -/
def Signature.shift (τ : Signature) (c : ℤ) : Signature where
  s l i := τ.s l (c + i)
  sign l i := τ.sign _ _
  anti l i := by rw [← add_assoc, τ.anti]

end Lax219221Proofs

namespace Lax219221.Signatures.Signature
export Lax219221Proofs.Signature (shift)
end Lax219221.Signatures.Signature

namespace Lax219221Proofs

open Lax219221.Caps Lax219221.OpenPairs Lax219221.Position Lax219221.Signatures
open Lax219221.PowersOfTwo (B)
open Polynomial Finset

variable (K : Kind) (τ : Signature)

@[simp] theorem shift_s (c : ℤ) (l : ℕ) (i : ℤ) : (τ.shift c).s l i = τ.s l (c + i) := rfl

theorem coeff_shift (c : ℤ) (n : ℕ) (i : ℤ) : Lax219221.Signatures.coeff (τ.shift c) K n i = Lax219221.Signatures.coeff τ K n (c + i) := by
  cases K <;> cases n <;> simp [Lax219221.Signatures.coeff]

theorem above_shift (c i k j : ℤ) :
    Above K (τ.shift c) i k j ↔ Above K τ (c + i) (c + k) (c + j) := by
  unfold Above
  apply iff_of_eq; congr 1; funext n
  simp only [D, coeff_shift]; ring

theorem inK_shift (c : ℤ) (e : ℕ) (i : ℤ) : InK (τ.shift c) e i ↔ InK τ e (c + i) := Iff.rfl

theorem isCap_shift (c : ℤ) (S : Finset ℤ) :
    IsCap K (τ.shift c) (S : Set ℤ) ↔ IsCap K τ ((S.image fun i => c + i : Finset ℤ) : Set ℤ) := by
  constructor
  · intro H a ha b hb hab k h1 h2
    obtain ⟨a, ha', rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨b, hb', rfl⟩ := mem_image.1 (mem_coe.1 hb)
    have := (above_shift K τ c a (k - c) b).1
      (H a (mem_coe.2 ha') b (mem_coe.2 hb') (by simpa using hab) (k - c) (by linarith)
        (by linarith))
    rwa [show c + (k - c) = k by ring] at this
  · intro H a ha b hb hab k h1 h2
    exact (above_shift K τ c a k b).2 (H _ (mem_coe.2 (mem_image_of_mem _ (mem_coe.1 ha))) _
      (mem_coe.2 (mem_image_of_mem _ (mem_coe.1 hb))) (by linarith) _ (by linarith)
      (by linarith))

open Classical in
/-- The caps in `{0, …, 2^μ - 1}`. -/
noncomputable def blockCaps (n : ℕ) : Finset (Finset ℤ) :=
  (Ico (0 : ℤ) n).powerset.filter fun S : Finset ℤ => IsCap K τ (S : Set ℤ)

/-- Caps, sorted by their last element. -/
theorem blockCaps_succ (n : ℕ) {E : ℕ} (hE : ∀ e : ℕ, (2 : ℤ) ^ e < n + 1 ↔ e < E) :
    ∑ S ∈ blockCaps K τ (n + 1), (X : ℚ[X]) ^ S.card =
      ∑ S ∈ blockCaps K τ n, X ^ S.card + X * tail (τ.shift n) E := by
  classical
  have hf : Function.Injective fun i : ℤ => (n : ℤ) + i := fun a b h => by simpa using h
  have h1 : blockCaps K τ (n + 1) = blockCaps K τ n ∪
      ((((Ioo (-((n : ℤ) + 1)) 0).powerset.filter fun S : Finset ℤ =>
        IsCap K (τ.shift n) (insert 0 (S : Set ℤ))).image
          (Finset.image fun i : ℤ => (n : ℤ) + i)).image (insert (n : ℤ))) := by
    have hins : ∀ T : Finset ℤ, (insert (0 : ℤ) T).image (fun i : ℤ => (n : ℤ) + i) =
        insert (n : ℤ) (T.image fun i : ℤ => (n : ℤ) + i) := fun T => by
      rw [image_insert, add_zero]
    ext S
    simp only [blockCaps, mem_union, mem_filter, mem_powerset, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨h2, h3⟩
      by_cases hn : (n : ℤ) ∈ S
      · right
        have h4 : insert (n : ℤ)
            (((S.erase n).image fun i : ℤ => i - n).image fun i : ℤ => (n : ℤ) + i) = S := by
          rw [image_image]
          have : ((fun i : ℤ => (n : ℤ) + i) ∘ fun i : ℤ => i - n) = id := by
            funext i; simp
          rw [this, image_id, insert_erase hn]
        refine ⟨(S.erase n).image fun i : ℤ => i - n, ⟨?_, ?_⟩, h4⟩
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
          have := mem_Ico.1 (h2 (mem_of_mem_erase hy))
          have := ne_of_mem_erase hy
          push_cast at *
          rw [mem_Ioo]; omega
        · have := (isCap_shift K τ n (insert 0 ((S.erase n).image fun i : ℤ => i - n))).2
            (by rw [hins, h4]; exact h3)
          rwa [coe_insert] at this
      · left
        refine ⟨fun x hx => ?_, h3⟩
        have := mem_Ico.1 (h2 hx)
        have : x ≠ n := fun h => hn (h ▸ hx)
        push_cast at *
        rw [mem_Ico]; omega
    · rintro (⟨h2, h3⟩ | ⟨T, ⟨h2, h3⟩, rfl⟩)
      · exact ⟨h2.trans (Ico_subset_Ico_right (by push_cast; omega)), h3⟩
      · constructor
        · intro x hx
          rw [mem_insert, mem_image] at hx
          rw [mem_Ico]
          rcases hx with rfl | ⟨y, hy, rfl⟩
          · push_cast; omega
          · have := mem_Ioo.1 (h2 hy)
            push_cast; omega
        · rw [← hins, ← isCap_shift, coe_insert]
          exact h3
  have hnot : ∀ T ∈ (((Ioo (-((n : ℤ) + 1)) 0).powerset.filter fun S : Finset ℤ =>
        IsCap K (τ.shift n) (insert 0 (S : Set ℤ))).image
          (Finset.image fun i : ℤ => (n : ℤ) + i)), (n : ℤ) ∉ T := by
    intro T hT hn
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
    obtain ⟨y, hy, h⟩ := mem_image.1 hn
    have := mem_Ioo.1 (mem_powerset.1 (mem_filter.1 hS).1 hy)
    omega
  rw [h1, sum_union, sum_image]
  · congr 1
    rw [← tail_sum K (τ.shift n) hE, ← sum_image_family hf (filter _ _), mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [card_insert_of_notMem (hnot T hT), pow_succ']
  · intro S hS T hT h
    have := congrArg (fun A => A.erase (n : ℤ)) h
    simpa only [erase_insert (hnot S hS), erase_insert (hnot T hT)] using this
  · rw [disjoint_left]
    intro S hS hS'
    obtain ⟨T, -, rfl⟩ := mem_image.1 hS'
    have := mem_Ico.1 (mem_powerset.1 (mem_filter.1 hS).1 (mem_insert_self _ _))
    omega

open Classical in
theorem blockCaps_eq (μ n : ℕ) (hn : n ≤ 2 ^ μ) :
    ∑ S ∈ blockCaps K τ n, (X : ℚ[X]) ^ S.card = 1 + ∑ m ∈ range n, (X +
      (∑ e ∈ range μ, if 2 ^ e ≤ m ∧ InK τ e m then X ^ 2 else 0) +
      ∑ e ∈ Ico 1 μ, if 2 ^ e ≤ m ∧ InK τ e m then X ^ 3 else 0) := by
  induction n with
  | zero =>
    have : blockCaps K τ 0 = {∅} := by
      ext S
      simp only [blockCaps, mem_filter, mem_powerset, mem_singleton, Nat.cast_zero, Ico_self,
        subset_empty, and_iff_left_iff_imp]
      rintro rfl a ha
      simp at ha
    simp [this]
  | succ n ih =>
    -- `E` is the number of `e` with `2^e ≤ n`
    obtain ⟨E, hE, hEμ⟩ : ∃ E : ℕ, (∀ e : ℕ, 2 ^ e ≤ n ↔ e < E) ∧ E ≤ μ := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · refine ⟨0, fun e => ?_, by omega⟩
        have : 0 < 2 ^ e := by positivity
        omega
      · refine ⟨Nat.log 2 n + 1, fun e => ?_, ?_⟩
        · rw [Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) (by omega)]
        · exact Nat.log_lt_of_lt_pow (by omega) (by omega)
    have hE' : ∀ e : ℕ, (2 : ℤ) ^ e < n + 1 ↔ e < E := fun e => by
      rw [← hE e, Int.lt_add_one_iff]; exact_mod_cast Iff.rfl
    rw [blockCaps_succ K τ n hE', ih (by omega), sum_range_succ, add_assoc]
    congr 2
    have hK : ∀ e, InK (τ.shift n) e 0 ↔ InK τ e n := fun e => by rw [inK_shift, add_zero]
    simp only [tail, hK, mul_add, mul_one, mul_sum, hE]
    congr 1
    · congr 1
      rw [← sum_subset (range_subset_range.2 hEμ)]
      · refine sum_congr rfl fun e he => ?_
        rw [mem_range] at he
        simp only [he, true_and]
        split_ifs <;> ring
      · intro e _ he
        rw [mem_range] at he
        simp [he]
    · rw [← sum_subset (Ico_subset_Ico_right hEμ)]
      · refine sum_congr rfl fun e he => ?_
        simp only [(mem_Ico.1 he).2, true_and]
        split_ifs <;> ring
      · intro e he he'
        rw [mem_Ico] at he he'
        simp [show ¬e < E by omega]

open Classical in
/-- The number of `m < 2^μ` with `m ≥ 2^e` and `m ∈ K_e`. -/
theorem count_ge (e d : ℕ) :
    ((range (2 ^ (e + d))).filter fun m : ℕ => 2 ^ e ≤ m ∧ InK τ e m).card = 2 ^ d - 1 := by
  have h1 := count_InK τ e d
  have h2 := count_InK τ e 0
  rw [add_zero, pow_zero] at h2
  have h3 : ((range (2 ^ (e + d))).filter fun m : ℕ => InK τ e m) =
      ((range (2 ^ e)).filter fun m : ℕ => InK τ e m) ∪
      ((range (2 ^ (e + d))).filter fun m : ℕ => 2 ^ e ≤ m ∧ InK τ e m) := by
    ext m
    simp only [mem_filter, mem_range, mem_union]
    have : 2 ^ e ≤ 2 ^ (e + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_cases h : m < 2 ^ e
    · have h4 : m < 2 ^ (e + d) := by omega
      simp [h, h4, not_le.2 h]
    · simp [h, not_lt.1 h]
  rw [h3, card_union_of_disjoint, h2] at h1
  · omega
  · rw [disjoint_left]
    intro m hm hm'
    simp only [mem_filter, mem_range] at hm hm'
    omega

theorem sum_pow_sub (μ : ℕ) :
    ∑ e ∈ range μ, ((2 ^ (μ - e) - 1 : ℕ) : ℚ) = 2 ^ (μ + 1) - μ - 2 := by
  induction μ with
  | zero => norm_num
  | succ μ ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, ih]
    have : 1 ≤ 2 ^ (μ + 1) := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this, Nat.sub_zero]
    ring

/-- An interval of `2^μ` consecutive integers contains `2^(μ+1) - μ - 2`
caps with two elements and `2^μ - μ - 1` caps with three elements. -/
theorem blockCaps_sum (μ : ℕ) :
    ∑ S ∈ blockCaps K τ (2 ^ μ), (X : ℚ[X]) ^ S.card = B μ := by
  classical
  rw [blockCaps_eq K τ μ _ le_rfl, sum_add_distrib, sum_add_distrib, sum_comm,
    sum_comm (s := range (2 ^ μ)) (t := Ico 1 μ)]
  have h : ∀ e < μ, ∀ Y : ℚ[X],
      (∑ m ∈ range (2 ^ μ), if 2 ^ e ≤ m ∧ InK τ e m then Y else 0) =
        C (((2 ^ (μ - e) - 1 : ℕ) : ℚ)) * Y := by
    intro e he Y
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have := count_ge τ e (μ - e)
    rw [show e + (μ - e) = μ by omega] at this
    rw [this]; exact (map_natCast C _).symm
  rw [sum_congr rfl fun e he => h e (mem_range.1 he) _,
    sum_congr rfl fun e he => h e (mem_Ico.1 he).2 _, ← sum_mul, ← sum_mul, ← map_sum, ← map_sum,
    sum_pow_sub]
  have h2 : ∑ e ∈ Ico 1 μ, ((2 ^ (μ - e) - 1 : ℕ) : ℚ) = 2 ^ μ - μ - 1 := by
    rcases Nat.eq_zero_or_pos μ with rfl | hμ
    · norm_num
    · have h3 := sum_pow_sub μ
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hμ] at h3
      have : 1 ≤ 2 ^ μ := Nat.one_le_two_pow
      push_cast [Nat.cast_sub this, Nat.sub_zero] at h3 ⊢
      have h4 : (2 : ℚ) ^ (μ + 1) = 2 * 2 ^ μ := by ring
      linarith
  rw [h2, B, sum_const, card_range, nsmul_eq_mul]
  simp only [map_pow, Nat.cast_pow, Nat.cast_ofNat, map_ofNat]
  ring

end Lax219221Proofs
