import Lax219221.OneLineHoles
import Lax219221.OpenPairs
import Lax219221.Position
import Lax219221.Signatures
import Lax219221Proofs.OddF

/-!
# Proposition 13: even `t`
-/

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.OpenPairs Lax219221.Position Lax219221.Signatures
open Polynomial Finset

variable (K : Kind) (τ : Signature)

theorem above_two (i k j : ℤ) :
    Above K τ (2 * i) (2 * k) (2 * j) ↔ Above K.next (τ.half 0) i k j := by
  have := above_half K τ 0 i k j
  simpa only [zero_add] using this

theorem below_two (i k j : ℤ) :
    Below K τ (2 * i) (2 * k) (2 * j) ↔ Below K.next (τ.half 0) i k j := by
  have := below_half K τ 0 i k j
  simpa only [zero_add] using this

theorem below_of_low {i k j : ℤ} (h1 : i < k) (h2 : k < j) (hi : τ.s 0 i = 1)
    (hk : τ.s 0 k = -1) (hj : τ.s 0 j = 1) : Below K τ i k j := by
  rw [← above_neg]
  exact above_of_high K τ.neg h1 h2 (by simp [hi]) (by simp [hk]) (by simp [hj])

/-- If no odd number is an interior vertex, the odd numbers can be omitted. -/
theorem U_half {t : ℤ}
    (h : τ.s 0 0 = 1 ∨ ∀ z, UpperChain K τ (2 * t) {z} → z % 2 = 0) :
    U K τ (2 * t) = U K.next (τ.half 0) t := by
  classical
  have hf : Function.Injective fun i : ℤ => 2 * i := fun a b h => by simpa using h
  have e0 : (0 : ℤ) = 2 * 0 := by ring
  have heven : ∀ k, k % 2 = 0 → τ.s 0 k = τ.s 0 0 := fun k hk => τ.s0_eq (by omega)
  have hodd : ∀ k, k % 2 = 1 → τ.s 0 k = -τ.s 0 0 := fun k hk => τ.s0_neg (by omega)
  -- an odd number above `0 t` is high
  have hlow : ∀ k, 0 < k → k < 2 * t → Above K τ 0 k (2 * t) → k % 2 = 1 → τ.s 0 0 = -1 := by
    intro k k1 k2 k3 k4
    refine (τ.sign 0 0).resolve_left fun h1 => k3.asymm ?_
    exact below_of_low K τ k1 k2 h1 (by rw [hodd k k4, h1]) (by rw [heven _ (by omega), h1])
  have hS2 : ∀ S, UpperChain K τ (2 * t) S → ∀ k ∈ S, k % 2 = 0 := by
    intro S hS k hk
    rcases h with h | h
    · by_contra h1
      obtain ⟨k1, k2, k3⟩ := hS.1 k hk
      have := hlow k k1 k2 k3 (by omega)
      omega
    · exact h k (hS.subset (singleton_subset_iff.2 hk))
  have hmem : ∀ (S : Finset ℤ) (p : ℤ), p ∈ insert 0 (insert (2 * t) (S.image fun i => 2 * i)) →
      ∃ p' ∈ insert 0 (insert t S), p = 2 * p' := by
    intro S p hp
    simp only [mem_insert, mem_image] at hp
    rcases hp with rfl | rfl | ⟨a, ha, rfl⟩
    · exact ⟨0, by simp, by ring⟩
    · exact ⟨t, by simp, rfl⟩
    · exact ⟨a, by simp [ha], rfl⟩
  have hmem' : ∀ (S : Finset ℤ) (p : ℤ), p ∈ insert 0 (insert t S) →
      2 * p ∈ insert 0 (insert (2 * t) (S.image fun i => 2 * i)) := by
    intro S p hp
    simp only [mem_insert, mem_image] at hp ⊢
    rcases hp with rfl | rfl | hp
    · simp
    · simp
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  have key : ∀ S, UpperChain K τ (2 * t) (S.image fun i => 2 * i) ↔
      UpperChain K.next (τ.half 0) t S := by
    intro S
    constructor
    · intro H
      refine ⟨fun k hk => ?_, fun k k1 k2 k3 p hp q hq k4 k5 => ?_⟩
      · obtain ⟨k1, k2, k3⟩ := H.1 (2 * k) (mem_image_of_mem _ hk)
        refine ⟨by omega, by omega, (above_two K τ 0 k t).1 (by rwa [mul_zero])⟩
      · refine (above_two K τ p k q).1 (H.2 (2 * k) (by omega) (by omega) ?_ _ (hmem' S p hp) _
          (hmem' S q hq) (by omega) (by omega))
        have := (above_two K τ 0 k t).2 k3
        rwa [mul_zero] at this
    · intro H
      refine ⟨fun k hk => ?_, fun k k1 k2 k3 p hp q hq k4 k5 => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
        obtain ⟨k1, k2, k3⟩ := H.1 i hi
        refine ⟨by omega, by omega, ?_⟩
        have := (above_two K τ 0 i t).2 k3
        rwa [mul_zero] at this
      · obtain ⟨p', hp', rfl⟩ := hmem S p hp
        obtain ⟨q', hq', rfl⟩ := hmem S q hq
        rcases Int.emod_two_eq_zero_or_one k with hk | hk
        · obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
          refine (above_two K τ p' k' q').2 (H.2 k' (by omega) (by omega) ?_ p' hp' q' hq'
            (by omega) (by omega))
          exact (above_two K τ 0 k' t).1 (by rwa [mul_zero])
        · have h0 := hlow k k1 k2 k3 hk
          exact above_of_high K τ k4 k5 (by rw [heven _ (by omega), h0])
            (by rw [hodd k hk, h0]; rfl) (by rw [heven _ (by omega), h0])
  rw [U, U, ← sum_image_family hf (upChains K.next (τ.half 0) t)]
  congr 1
  ext S
  rw [mem_upChains, mem_image]
  constructor
  · intro hS
    have hS' : (S.image fun k => k / 2).image (fun i => 2 * i) = S := by
      ext k
      simp only [mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have := hS2 S hS a ha
        rwa [show 2 * (a / 2) = a by omega]
      · intro hk
        have := hS2 S hS k hk
        exact ⟨k, hk, by omega⟩
    exact ⟨_, (mem_upChains _ _).2 ((key _).1 (by rw [hS']; exact hS)), hS'⟩
  · rintro ⟨T, hT, rfl⟩
    exact (key T).2 ((mem_upChains _ _).1 hT)

/-- The product `U_t(q) L_t(q)`, whose coefficients count the one-line holes. -/
noncomputable def P (K : Kind) (τ : Signature) (t : ℤ) : ℚ[X] := U K τ t * L K τ t

theorem P_neg (t : ℤ) : P K τ.neg t = P K τ t := UL_neg K τ t

theorem L_half {t : ℤ} (h : τ.s 0 0 = -1) : L K τ (2 * t) = L K.next (τ.half 0) t :=
  U_half K τ.neg (Or.inl (by simp [h]))

theorem P_half {t : ℤ} (h : ∀ σ : Signature, (σ = τ ∨ σ = τ.neg) →
    σ.s 0 0 = -1 → ∀ z, UpperChain K σ (2 * t) {z} → z % 2 = 0) :
    P K τ (2 * t) = P K.next (τ.half 0) t := by
  rcases τ.sign 0 0 with h0 | h0
  · rw [← P_neg K τ, ← P_neg K.next, ← Signature.half_neg, P, P,
      L_half K τ.neg (by simp [h0]),
      U_half K τ.neg (Or.inr (h τ.neg (Or.inr rfl) (by simp [h0])))]
  · rw [P, P, L_half K τ h0, U_half K τ (Or.inr (h τ (Or.inl rfl) h0))]

/-- An even number above `0 t` with the same leading term as `0` and `t` excludes odd interior
vertices. -/
theorem even_of_witness {t k : ℤ} (h0 : τ.s 0 0 = -1) (k1 : 0 < k) (k2 : k < 2 * t)
    (hk : Above K τ 0 k (2 * t)) (e1 : lead K τ k = lead K τ 0)
    (e2 : lead K τ (2 * t) = lead K τ 0) (he : k % 2 = 0) :
    ∀ z, UpperChain K τ (2 * t) {z} → z % 2 = 0 := by
  intro z hz
  by_contra hz2
  obtain ⟨z1, z2, -⟩ := hz.1 z (by simp)
  have a := lead_high K τ (k := z) (by rw [τ.s0_neg (i := 0) (by omega), h0]; rfl)
  have b := lead_low K τ h0
  rcases lt_or_gt_of_ne (show k ≠ z by omega) with h | h
  · have := lead_nonneg_of_above K τ (hz.2 k k1 k2 hk 0 (by simp) z (by simp) k1 h)
    simp only [D, e1] at this
    nlinarith
  · have := lead_nonneg_of_above K τ (hz.2 k k1 k2 hk z (by simp) (2 * t) (by simp) h k2)
    simp only [D, e1, e2] at this
    nlinarith

/-- If `t` is not a power of two, there is a number above `0 t`. -/
theorem exists_above {t : ℤ} (ht : 0 < t) (hp : ∀ e : ℕ, t ≠ 2 ^ e) :
    ∃ k, 0 < k ∧ k < t ∧ Above K τ 0 k t := by
  by_contra H
  have : OpenDown K τ.neg 0 t := fun k k1 k2 => by
    rw [above_neg, ← not_above K τ k1 k2]
    exact fun h => H ⟨k, k1, k2, h⟩
  obtain ⟨e, he, -⟩ := (openDown_iff K τ.neg ht).1 this
  exact hp e (by linarith)

/-- Proposition 13 for the types `F'` and `H`. -/
theorem P_even_G (hK : K ≠ .F) {t : ℤ} (ht : 0 < t) (hp : ∀ e : ℕ, t ≠ 2 ^ e) :
    P K τ (2 * t) = P K.next (τ.half 0) t := by
  refine P_half K τ fun σ _ h0 => ?_
  obtain ⟨k, k1, k2, k3⟩ := exists_above K.next (σ.half 0) ht hp
  have := (above_two K σ 0 k t).2 k3
  rw [mul_zero] at this
  exact even_of_witness K σ h0 (k := 2 * k) (by omega) (by omega) this
    (lead_two_of_ne K σ hK (by omega)) (lead_two_of_ne K σ hK (by omega)) (by omega)

/-- Proposition 13 for the type `F` and `4 ∣ t`. -/
theorem P_even_F_four {t : ℤ} (ht : 0 < t) (hp : ∀ e : ℕ, t ≠ 2 ^ e) :
    P .F τ (2 * (2 * t)) = P .G (τ.half 0) (2 * t) := by
  refine P_half .F τ fun σ _ h0 => ?_
  obtain ⟨k, k1, k2, k3⟩ := exists_above .F ((σ.half 0).half 0) ht hp
  have h1 := (above_two .G (σ.half 0) 0 k t).2 k3
  have := (above_two .F σ (2 * 0) (2 * k) (2 * t)).2 h1
  rw [mul_zero, mul_zero] at this
  exact even_of_witness .F σ h0 (k := 2 * (2 * k)) (by omega) (by omega) this
    (lead_four .F σ (by omega)) (lead_four .F σ (by omega)) (by omega)

/-- Proposition 13 for the type `F` and `t ≡ 2 (mod 4)`, `t ≥ 10`. -/
theorem P_even_F_two {t : ℤ} (ht : 5 ≤ t) (h2 : t % 2 = 1) :
    P .F τ (2 * t) = P .G (τ.half 0) t := by
  refine P_half .F τ fun σ _ h0 => ?_
  have g0 : lead .F σ 0 = -1 ∨ lead .F σ 0 = -3 := by
    rcases σ.sign 1 0 with h | h <;> simp [lead, Lax219221.Signatures.coeff, h0, h]
  have gt := leadF_two σ (i := 0) (j := 2 * t) (by omega)
  have g4 := lead_four .F σ (i := 0) (j := 4) (by omega)
  have g5 := lead_four .F σ (i := 2 * t) (j := 2 * t - 4) (by omega)
  rw [h0] at gt
  intro z hz
  by_contra hz2
  obtain ⟨z1, z2, -, z4⟩ := hz.block
  have a := lead_high .F σ (k := z) (by rw [σ.s0_neg (i := 0) (by omega), h0]; rfl)
  rcases g0 with g0 | g0
  · rw [g0] at gt g4
    have := z4 4 (by omega) (by omega) (by simp only [D, g0, gt, g4]; omega)
    simp only [D, g0, gt, g4] at this
    generalize lead .F σ z = g at *
    obtain h | h : g = 1 ∨ g = 2 ∨ g = 3 := by omega
    · subst h; omega
    · rcases h with h | h <;> subst h <;> omega
  · rw [g0] at gt
    rw [gt] at g5
    have := z4 (2 * t - 4) (by omega) (by omega) (by simp only [D, g0, gt, g5]; omega)
    simp only [D, g0, gt, g5] at this
    generalize lead .F σ z = g at *
    obtain h | h : g = 1 ∨ g = 2 ∨ g = 3 := by omega
    · subst h; omega
    · rcases h with h | h <;> subst h <;> omega

end Lax219221Proofs
