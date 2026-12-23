import Lax219221.Caps
import Lax219221.OneLineHoles
import Lax219221.OpenPairs
import Lax219221.Signatures
import Lax219221Proofs.Chains

/-!
# Caps which end at a given place
-/

namespace Lax219221Proofs

open Lax219221.Caps Lax219221.OneLineHoles Lax219221.OpenPairs Lax219221.Signatures
open Polynomial Finset

variable (K : Kind) (τ : Signature)

/-! ### Caps which end at a given place -/

open Classical in
/-- The polynomial `1 + ∑_{e < E} [0 ∈ K_e] q + ∑_{1 ≤ e < E} [0 ∈ K_e] q²`. -/
noncomputable def tail (σ : Signature) (E : ℕ) : ℚ[X] :=
  1 + (∑ e ∈ range E, if InK σ e 0 then X else 0) + ∑ e ∈ Ico 1 E, if InK σ e 0 then X ^ 2 else 0

/-- Caps ending in `0`, without the element `0`. -/
theorem cap_tail_iff (S : Finset ℤ) (hS : ∀ k ∈ S, k < 0) :
    IsCap K τ (insert 0 (S : Set ℤ)) ↔ S = ∅ ∨ (∃ e, InK τ e 0 ∧ S = {-2 ^ e}) ∨
      ∃ e, 1 ≤ e ∧ InK τ e 0 ∧ S = {-2 ^ e, -2 ^ (e - 1)} := by
  have hK : ∀ e : ℕ, InK τ e (-2 ^ e) ↔ InK τ e 0 := fun e => by
    have := inK_add_mul τ (e := e) (i := 0) (n := -1)
    rwa [show (0 : ℤ) + 2 ^ e * -1 = -2 ^ e by ring] at this
  have hp : ∀ e : ℕ, (0 : ℤ) < 2 ^ e := fun e => by positivity
  constructor
  · intro H
    have sub : ∀ {T : Set ℤ}, T ⊆ insert 0 (S : Set ℤ) → IsCap K τ T :=
      fun hT a ha b hb => H a (hT ha) b (hT hb)
    have one : ∀ k ∈ S, ∃ e : ℕ, k = -2 ^ e ∧ InK τ e 0 := by
      intro k hk
      obtain ⟨e, h1, h2⟩ := (cap_two K τ (hS k hk)).1 (sub (by
        intro x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_coe]
        rintro (rfl | rfl) <;> simp [hk]))
      have : k = -2 ^ e := by linarith
      exact ⟨e, this, (hK e).1 (this ▸ h2)⟩
    have two : ∀ k ∈ S, ∀ l ∈ S, k < l →
        ∃ e : ℕ, k = -2 ^ (e + 1) ∧ l = -2 ^ e ∧ InK τ (e + 1) 0 := by
      intro k hk l hl hkl
      obtain ⟨e, h1, h2, h3⟩ := (cap_three K τ hkl (hS l hl)).1 (sub (by
        intro x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_coe]
        rintro (rfl | rfl | rfl) <;> simp [hk, hl]))
      have : k = -2 ^ (e + 1) := by linarith
      exact ⟨e, this, by rw [h1, this]; ring, (hK _).1 (this ▸ h3)⟩
    rcases S.eq_empty_or_nonempty with h0 | hne
    · exact Or.inl h0
    right
    set m := S.min' hne with hm
    have hmS : m ∈ S := S.min'_mem hne
    by_cases h1 : S = {m}
    · obtain ⟨e, he, he'⟩ := one m hmS
      exact Or.inl ⟨e, he', by rw [← he]; exact h1⟩
    · right
      obtain ⟨l, hl, hlm⟩ : ∃ l ∈ S, l ≠ m := by
        by_contra hc
        push Not at hc
        exact h1 (eq_singleton_iff_unique_mem.2 ⟨hmS, hc⟩)
      have hml : m < l := lt_of_le_of_ne (S.min'_le l hl) (Ne.symm hlm)
      obtain ⟨e, he1, he2, he3⟩ := two m hmS l hl hml
      refine ⟨e + 1, by omega, he3, ?_⟩
      rw [Nat.add_sub_cancel, ← he1, ← he2]
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        by_cases hxm : x = m
        · exact Or.inl hxm
        · obtain ⟨e', h1', h2', -⟩ := two m hmS x hx
            (lt_of_le_of_ne (S.min'_le x hx) (Ne.symm hxm))
          right
          rw [he1, pow_succ, pow_succ] at h1'
          linarith
      · rintro (rfl | rfl) <;> assumption
  · rintro (rfl | ⟨e, h1, rfl⟩ | ⟨e, h1, h2, rfl⟩)
    · intro a ha b hb hab
      simp only [coe_empty, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at ha hb
      omega
    · have := (cap_two K τ (i := -2 ^ e) (j := 0) (by have := hp e; omega)).2
        ⟨e, by ring, (hK e).2 h1⟩
      convert this using 1
      simp [Set.pair_comm]
    · obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
      have h3 := hp d
      have h4 : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
      have := (cap_three K τ (i := -2 ^ (d + 1)) (j := -2 ^ d) (k := 0) (by omega) (by omega)).2
        ⟨d, by rw [h4]; ring, by ring, (hK _).2 h2⟩
      convert this using 1
      rw [Nat.add_sub_cancel]
      ext x; simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

open Classical in
theorem tail_sum {N : ℤ} {E : ℕ} (hE : ∀ e : ℕ, (2 : ℤ) ^ e < N ↔ e < E) :
    ∑ S ∈ (Ioo (-N) 0).powerset.filter (fun S : Finset ℤ => IsCap K τ (insert 0 (S : Set ℤ))),
      (X : ℚ[X]) ^ S.card = tail τ E := by
  have hp : ∀ e : ℕ, (0 : ℤ) < 2 ^ e := fun e => by positivity
  have hinj : ∀ a b : ℕ, (2 : ℤ) ^ a = 2 ^ b → a = b := fun a b h =>
    Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h)
  have hlt : ∀ e, 1 ≤ e → (-2 : ℤ) ^ 0 * -2 ^ e < -2 ^ (e - 1) := by
    intro e he
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    have := hp d
    rw [Nat.add_sub_cancel, pow_succ]; omega
  simp only [pow_zero, one_mul] at hlt
  have hfam : (Ioo (-N) 0).powerset.filter (fun S : Finset ℤ => IsCap K τ (insert 0 (S : Set ℤ))) =
      {∅} ∪ (((range E).filter fun e => InK τ e 0).image fun e => ({-2 ^ e} : Finset ℤ)) ∪
        (((Ico 1 E).filter fun e => InK τ e 0).image
          fun e => ({-2 ^ e, -2 ^ (e - 1)} : Finset ℤ)) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_union, mem_singleton, mem_image, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (cap_tail_iff K τ S fun k hk => (mem_Ioo.1 (h1 hk)).2).1 h2 with
        h | ⟨e, h3, rfl⟩ | ⟨e, h3, h4, rfl⟩
      · exact Or.inl (Or.inl h)
      · refine Or.inl (Or.inr ⟨e, ⟨(hE e).1 ?_, h3⟩, rfl⟩)
        have := (mem_Ioo.1 (h1 (mem_singleton_self _))).1
        omega
      · refine Or.inr ⟨e, ⟨⟨h3, (hE e).1 ?_⟩, h4⟩, rfl⟩
        have := (mem_Ioo.1 (h1 (mem_insert_self _ _))).1
        omega
    · rintro ((rfl | ⟨e, ⟨h1, h2⟩, rfl⟩) | ⟨e, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact ⟨by simp, (cap_tail_iff K τ ∅ (by simp)).2 (Or.inl rfl)⟩
      · have h4 := (hE e).2 h1
        have h5 := hp e
        refine ⟨?_, (cap_tail_iff K τ _ (by simp [h5])).2 (Or.inr (Or.inl ⟨e, h2, rfl⟩))⟩
        intro x hx; rw [mem_singleton] at hx; rw [mem_Ioo]; omega
      · have h4 := (hE e).2 h2
        have h5 := hp e
        have h6 := hp (e - 1)
        have h7 := hlt e h1
        have hb : ∀ x ∈ ({-2 ^ e, -2 ^ (e - 1)} : Finset ℤ), -N < x ∧ x < 0 := by
          intro x hx; rw [mem_insert, mem_singleton] at hx; omega
        exact ⟨fun x hx => mem_Ioo.2 (hb x hx), (cap_tail_iff K τ _ fun x hx => (hb x hx).2).2
          (Or.inr (Or.inr ⟨e, h1, h3, rfl⟩))⟩
  have hc : ∀ e, 1 ≤ e → ({-2 ^ e, -2 ^ (e - 1)} : Finset ℤ).card = 2 := fun e he =>
    card_pair (hlt e he).ne
  rw [hfam, sum_union, sum_union, sum_image, sum_image, sum_filter, sum_filter, tail]
  · congr 1
    · congr 1
      · simp
      · exact sum_congr rfl fun e _ => by simp
    · refine sum_congr rfl fun e he => ?_
      rw [hc e (mem_Ico.1 he).1]
  · intro a ha b hb hab
    beta_reduce at hab
    have ha' := (mem_Ico.1 (mem_filter.1 (mem_coe.1 ha)).1).1
    have hb' := (mem_Ico.1 (mem_filter.1 (mem_coe.1 hb)).1).1
    have h1 : (-2 ^ a : ℤ) ∈ ({-2 ^ b, -2 ^ (b - 1)} : Finset ℤ) := by
      rw [← hab]; simp
    have h2 : (-2 ^ b : ℤ) ∈ ({-2 ^ a, -2 ^ (a - 1)} : Finset ℤ) := by
      rw [hab]; simp
    rw [mem_insert, mem_singleton] at h1 h2
    have := hlt a ha'
    have := hlt b hb'
    exact hinj a b (by omega)
  · intro a _ b _ hab
    have : (-2 ^ a : ℤ) = -2 ^ b := singleton_injective hab
    exact hinj a b (by omega)
  · rw [disjoint_left]
    rintro S h1 h2
    obtain ⟨e, -, rfl⟩ := mem_image.1 h2
    simp at h1
  · rw [disjoint_left]
    rintro S h1 h2
    obtain ⟨e, he, rfl⟩ := mem_image.1 h2
    have h3 := hc e (mem_Ico.1 (mem_filter.1 he).1).1
    rcases mem_union.1 h1 with h | h
    · rw [mem_singleton.1 h] at h3; simp at h3
    · obtain ⟨e', -, h'⟩ := mem_image.1 h
      rw [← h'] at h3; simp at h3

/-- If upper chains correspond to the caps ending in `0` of another function on
`(-N, 0)`, by the map `i ↦ t + π i`, then `U_t` is given by the polynomial `tail`. -/
theorem U_eq_tail {t π N : ℤ} {E : ℕ} (hπ : 0 < π) (K' : Kind) (σ : Signature)
    (hE : ∀ e : ℕ, (2 : ℤ) ^ e < N ↔ e < E)
    (h1 : ∀ S, UpperChain K τ t S → ∀ k ∈ S, ∃ i, -N < i ∧ i < 0 ∧ k = t + π * i)
    (h2 : ∀ S : Finset ℤ, (∀ i ∈ S, -N < i ∧ i < 0) →
      (UpperChain K τ t (S.image fun i => t + π * i) ↔ IsCap K' σ (insert 0 (S : Set ℤ)))) :
    U K τ t = tail σ E := by
  classical
  have hf : Function.Injective fun i : ℤ => t + π * i := fun a b h => by
    have : π * a = π * b := by simpa using h
    exact mul_left_cancel₀ hπ.ne' this
  rw [← tail_sum K' σ hE, ← sum_image_family hf, U]
  congr 1
  ext S
  rw [mem_upChains, mem_image]
  constructor
  · intro hS
    have hS' : ((Ioo (-N) 0).filter fun i => t + π * i ∈ S).image (fun i => t + π * i) = S := by
      ext k
      simp only [mem_image, mem_filter, mem_Ioo]
      constructor
      · rintro ⟨i, ⟨-, h⟩, rfl⟩; exact h
      · intro hk
        obtain ⟨i, h3, h4, rfl⟩ := h1 S hS k hk
        exact ⟨i, ⟨⟨h3, h4⟩, hk⟩, rfl⟩
    refine ⟨_, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩, hS'⟩
    refine (h2 _ fun i hi => mem_Ioo.1 (mem_filter.1 hi).1).1 ?_
    rw [hS']; exact hS
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨h3, h4⟩ := mem_filter.1 hT
    exact (h2 T fun i hi => mem_Ioo.1 (mem_powerset.1 h3 hi)).2 h4

end Lax219221Proofs
