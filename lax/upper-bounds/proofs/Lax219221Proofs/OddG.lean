import Lax219221.OneLineHoles
import Lax219221.Position
import Lax219221.Signatures
import Lax219221Proofs.Tail

/-!
# Proposition 11: odd `t`, types `F'` and `H`
-/

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
open Polynomial Finset

variable (K : Kind) (τ : Signature)

theorem D_two_of_eq {u : ℤ → ℤ} {i k j : ℤ} (h : u k = u i) :
    D u i k j = (u k - u j) * (k - i) := by
  rw [D, ← h]; ring

theorem D_two_of_eq' {u : ℤ → ℤ} {i k j : ℤ} (h : u k = u j) :
    D u i k j = (u k - u i) * (j - k) := by
  rw [D, ← h]; ring

theorem half_mem {t : ℤ} {σ : Signature} (K : Kind) {i k j : ℤ} :
    Above K σ (t + 2 * i) (t + 2 * k) (t + 2 * j) ↔ Above K.next (σ.half t) i k j :=
  above_half K σ t i k j

theorem U_odd_G (hK : K ≠ .F) {t : ℤ} {E : ℕ} (ht : t % 2 = 1) (h3 : 0 < t)
    (h0 : τ.s 0 0 = -1)
    (hE : ∀ e : ℕ, (2 : ℤ) ^ (e + 1) < t ↔ e < E) :
    U K τ t = tail (τ.half t) E := by
  have e : ∀ k, lead K τ k = τ.s 0 k := fun k => by cases K <;> simp_all [lead, Lax219221.Signatures.coeff]
  have hg0 : ∀ k, k % 2 = 0 → lead K τ k = -1 := fun k h => by
    rw [e, ← h0]; exact τ.s0_eq (by omega)
  have hg1 : ∀ k, k % 2 = 1 → lead K τ k = 1 := fun k h => by
    rw [e, τ.s0_neg (i := 0) (by omega), h0]; rfl
  have hab : ∀ k, 0 < k → k < t → (Above K τ 0 k t ↔ k % 2 = 1) := by
    intro k h1 h2
    constructor
    · intro h
      by_contra h3
      have := lead_nonneg_of_above K τ h
      rw [D_two_of_eq (by rw [hg0 k (by omega), hg0 0 (by omega)]), hg0 k (by omega),
        hg1 t ht] at this
      omega
    · intro h
      refine above_of_lead K τ ?_
      rw [D_two_of_eq' (by rw [hg1 k h, hg1 t ht]), hg1 k h, hg0 0 (by omega)]
      omega
  refine U_eq_tail K τ (π := 2) (N := (t + 1) / 2) (by norm_num) K.next (τ.half t) (fun e => ?_) ?_ ?_
  · rw [← hE e, pow_succ]; omega
  · intro S hS k hk
    obtain ⟨h1, h2, h3⟩ := hS.1 k hk
    have := (hab k h1 h2).1 h3
    exact ⟨(k - t) / 2, by omega, by omega, by omega⟩
  · intro S hS
    constructor
    · intro H i hi j hj hij k hik hkj
      have hm : ∀ i ∈ insert 0 (S : Set ℤ), -((t + 1) / 2) < i ∧ i ≤ 0 ∧
          t + 2 * i ∈ insert 0 (insert t (S.image fun i => t + 2 * i)) := by
        intro i hi
        rcases hi with rfl | hi
        · exact ⟨by omega, le_refl _, by simp⟩
        · exact ⟨(hS i hi).1, (hS i hi).2.le,
            mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi))⟩
      obtain ⟨h1, h2, h3⟩ := hm i hi
      obtain ⟨h4, h5, h6⟩ := hm j hj
      exact (half_mem K).1 (H.2 (t + 2 * k) (by omega) (by omega)
        ((hab _ (by omega) (by omega)).2 (by omega)) _ h3 _ h6 (by omega) (by omega))
    · intro H
      refine ⟨fun k hk => ?_, fun k h1 h2 h3 p hp q hq h4 h5 => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
        have := hS i hi
        exact ⟨by omega, by omega, (hab _ (by omega) (by omega)).2 (by omega)⟩
      · have hk := (hab k h1 h2).1 h3
        have hm : ∀ p ∈ insert 0 (insert t (S.image fun i => t + 2 * i)),
            p = 0 ∨ ∃ i ∈ insert 0 (S : Set ℤ), p = t + 2 * i := by
          intro p hp
          simp only [mem_insert, mem_image] at hp
          rcases hp with rfl | rfl | ⟨i, hi, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨0, by simp, by ring⟩
          · exact Or.inr ⟨i, by simp [hi], rfl⟩
        rcases hm q hq with rfl | ⟨j, hj, rfl⟩
        · omega
        rcases hm p hp with rfl | ⟨i, hi, rfl⟩
        · refine above_of_lead K τ ?_
          rw [D_two_of_eq' (by rw [hg1 k hk, hg1 _ (by omega)]), hg1 k hk, hg0 0 (by omega)]
          omega
        · obtain ⟨k', rfl⟩ : ∃ k', k = t + 2 * k' := ⟨(k - t) / 2, by omega⟩
          exact (half_mem K).2 (H i hi j hj (by omega) k' (by omega) (by omega))

end Lax219221Proofs
