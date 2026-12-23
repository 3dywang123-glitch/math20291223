import Lax219221.OneLineHoles
import Lax219221.Position
import Lax219221.Signatures
import Lax219221Proofs.Tail
import Lax219221Proofs.OddFCases

/-!
# Proposition 12: the case `(l, h) = (-1, 1)`, and small `t`
-/

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
open Polynomial Finset

variable {τ : Signature} {t : ℤ}

theorem above_quarter (τ : Signature) (c i k j : ℤ) :
    Above .F τ (c + 4 * i) (c + 4 * k) (c + 4 * j) ↔ Above .F ((τ.half c).half 0) i k j := by
  have h1 := above_half .F τ c (0 + 2 * i) (0 + 2 * k) (0 + 2 * j)
  have h2 := above_half .G (τ.half c) 0 i k j
  have e : ∀ i, c + 2 * (0 + 2 * i) = c + 4 * i := fun i => by ring
  rw [e, e, e] at h1
  exact h1.trans h2

theorem hc_of {l h : ℤ} (ht : t % 2 = 1) (H : Heights τ t l h) (k : ℤ) :
    k % 4 = 0 ∧ lead .F τ k = l ∨ k % 4 = 2 ∧ lead .F τ k = -4 - l ∨
      (k - t) % 4 = 0 ∧ lead .F τ k = h ∨ (k - t) % 4 = 2 ∧ lead .F τ k = 4 - h := by
  obtain ⟨a1, a2, a3, a4⟩ := H k
  rcases four_cases ht k with p | p | p | p
  · exact Or.inl ⟨p, a1 p⟩
  · exact Or.inr (Or.inl ⟨p, a2 p⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, a3 p⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p, a4 p⟩))

/-- Case `(l, h) = (-1, 1)`, `t ≥ 7`. -/
theorem U_m1_1 (ht : t % 2 = 1) (h7 : 7 ≤ t) (H : Heights τ t (-1) 1) {E : ℕ}
    (hE : ∀ e : ℕ, (2 : ℤ) ^ (e + 2) < t ↔ e < E) :
    U .F τ t = tail ((τ.half t).half 0) E := by
  have e0 : lead .F τ 0 = -1 := (H 0).1 (by simp)
  have et : lead .F τ t = 1 := (H t).2.2.1 (by simp)
  have e4 : lead .F τ (t - 4) = 1 := (H (t - 4)).2.2.1 (by omega)
  have hcl : ∀ k, 0 < k → k < t → Above .F τ 0 k t →
      (k - t) % 4 = 0 ∧ lead .F τ k = 1 ∨ (k - t) % 4 = 2 ∧ lead .F τ k = 3 := by
    intro k k1 k2 k3
    have := lead_nonneg_of_above .F τ k3
    simp only [D, e0, et] at this
    rcases hc_of ht H k with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rw [q] at this ⊢ <;> omega
  refine U_eq_tail .F τ (π := 4) (N := (t + 3) / 4) (by norm_num) .F _ (fun e => ?_) ?_ ?_
  · rw [← hE e, pow_add]; omega
  · intro S hS k hk
    obtain ⟨k1, k2, k3⟩ := hS.1 k hk
    rcases hcl k k1 k2 k3 with ⟨p, -⟩ | ⟨p, q⟩
    · exact ⟨(k - t) / 4, by omega, by omega, by omega⟩
    · exfalso
      obtain ⟨-, -, -, z4⟩ := (hS.subset (singleton_subset_iff.2 hk)).block
      have := z4 (t - 4) (by omega) (by omega) (by simp only [D, e0, et, e4]; omega)
      simp only [D, e0, et, e4, q] at this
      omega
  · intro S hS
    constructor
    · intro HS i hi j hj hij k hik hkj
      have hm : ∀ i ∈ insert 0 (S : Set ℤ), -((t + 3) / 4) < i ∧ i ≤ 0 ∧
          t + 4 * i ∈ insert 0 (insert t (S.image fun i => t + 4 * i)) := by
        intro i hi
        rcases hi with rfl | hi
        · exact ⟨by omega, le_refl _, by simp⟩
        · exact ⟨(hS i hi).1, (hS i hi).2.le,
            mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi))⟩
      obtain ⟨h1, h2, h3⟩ := hm i hi
      obtain ⟨h4, h5, h6⟩ := hm j hj
      refine (above_quarter τ t i k j).1 (HS.2 (t + 4 * k) (by omega) (by omega)
        (above_of_lead .F τ ?_) _ h3 _ h6 (by omega) (by omega))
      simp only [D, e0, et, (H (t + 4 * k)).2.2.1 (by omega)]; omega
    · intro HS
      have hg : ∀ i, lead .F τ (t + 4 * i) = 1 := fun i => (H _).2.2.1 (by omega)
      refine ⟨fun k hk => ?_, fun k h1 h2 h3 p hp q hq h4 h5 => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
        have := hS i hi
        refine ⟨by omega, by omega, above_of_lead .F τ ?_⟩
        simp only [D, e0, et, hg]; omega
      · have hm : ∀ p ∈ insert 0 (insert t (S.image fun i => t + 4 * i)),
            p = 0 ∨ ∃ i ∈ insert 0 (S : Set ℤ), p = t + 4 * i := by
          intro p hp
          simp only [mem_insert, mem_image] at hp
          rcases hp with rfl | rfl | ⟨i, hi, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨0, by simp, by ring⟩
          · exact Or.inr ⟨i, by simp [hi], rfl⟩
        rcases hm q hq with rfl | ⟨j, hj, rfl⟩
        · omega
        rcases hcl k h1 h2 h3 with ⟨a, b⟩ | ⟨a, b⟩
        · rcases hm p hp with rfl | ⟨i, hi, rfl⟩
          · refine above_of_lead .F τ ?_
            simp only [D, e0, hg, b]; omega
          · obtain ⟨k', rfl⟩ : ∃ k', k = t + 4 * k' := ⟨(k - t) / 4, by omega⟩
            exact (above_quarter τ t i k' j).2 (HS i hi j hj (by omega) k' (by omega) (by omega))
        · refine above_of_lead .F τ ?_
          rcases hm p hp with rfl | ⟨i, hi, rfl⟩
          · simp only [D, e0, hg, b]; omega
          · simp only [D, hg, b]; omega

/-- `t = 3`: one chain with an interior vertex, in all four cases. -/
theorem U_three {l h : ℤ} (hl : l = -1 ∨ l = -3) (hh : h = 1 ∨ h = 3) (H : Heights τ 3 l h) :
    U .F τ 3 = 1 + X := by
  refine U_single (a := 0) (b := 1) (by norm_num) H rfl ((H 1).2.2.2 (by norm_num)) (by omega)
    (by omega) ?_ ?_
  · intro k g k1 k2 k3 k4
    rcases hl with rfl | rfl <;> rcases hh with rfl | rfl <;>
    rcases k3 with ⟨k3, k5⟩ | ⟨k3, k5⟩ | ⟨k3, k5⟩ | ⟨k3, k5⟩ <;> subst k5 <;> omega
  · intro z g z1 z2 z3 z4 z5 z6 z7 z8
    clear z5 z6 z7 z8
    rcases hl with rfl | rfl <;> rcases hh with rfl | rfl <;>
    rcases z3 with ⟨z3, z9⟩ | ⟨z3, z9⟩ | ⟨z3, z9⟩ | ⟨z3, z9⟩ <;> subst z9 <;> omega

/-- `t = 5`, case `(-1, 1)`. -/
theorem U_five_m1_1 (H : Heights τ 5 (-1) 1) : U .F τ 5 = (1 + X) ^ 2 := by
  refine U_pair (a := 1) (b := 3) (by norm_num) H ((H 1).2.2.1 (by norm_num))
    ((H 3).2.2.2 (by norm_num)) (by omega) (by omega) (by omega) ?_ ?_
  · heights3
  · heights4

/-- `t = 5`, case `(-1, 3)`. -/
theorem U_five_m1_3 (H : Heights τ 5 (-1) 3) : U .F τ 5 = 1 + X := by
  refine U_single (a := 0) (b := 1) (by norm_num) H rfl ((H 1).2.2.1 (by norm_num)) (by omega)
    (by omega) ?_ ?_
  · heights3
  · heights4

end Lax219221Proofs
