import Lax363997.Packing
import Lax363997Proofs.Basic
import Mathlib.Tactic

/-!
# The bound for the close pairs in a set with smallest distance `δ`
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.ClosePairs

/-- If the points of `Q` have pairwise distances at least `δ`, then `E_ρ(Q) ≤ 4 |Q| ρ / δ²`. This follows from
the case `δ = 1` by scaling. -/
lemma energy_le {Q : Finset Plane} {δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → δ ≤ dist p q) {ρ : ℝ} (hρ : 0 < ρ) :
    energy ρ Q ≤ 4 * Q.card * ρ / δ ^ 2 := by
  classical
  set f : Plane → Plane := fun x => δ⁻¹ • x with hf
  have hinj : Function.Injective f := smul_right_injective _ (inv_pos.2 hδ).ne'
  have hd : ∀ x y : Plane, dist (f x) (f y) = dist x y / δ := fun x y => by
    rw [hf, dist_smul₀, Real.norm_of_nonneg (inv_pos.2 hδ).le, inv_mul_eq_div]
  have h1 : ∀ p ∈ Q.image f, ∀ q ∈ Q.image f, p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hpq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [hd, one_le_div hδ]
    exact hQ x hx y hy fun h => hpq (congrArg f h)
  have h2 := Lax363997.Packing.energy_le h1 (div_pos hρ hδ)
  rw [Finset.card_image_of_injective _ hinj] at h2
  have h3 : energy (ρ / δ) (Q.image f) = δ * energy ρ Q := by
    unfold energy
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine (Finset.sum_nbij (fun e : Plane × Plane => (f e.1, f e.2)) ?_ ?_ ?_ ?_).symm
    · intro e he
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 he
      obtain ⟨h6, h7, h8⟩ := Finset.mem_offDiag.1 h4
      refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨Finset.mem_image_of_mem f h6,
        Finset.mem_image_of_mem f h7, fun h => h8 (hinj h)⟩, ?_⟩
      rw [hd]
      exact div_le_div_of_nonneg_right h5 hδ.le
    · intro e _ e' _ h
      exact Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))
    · rintro ⟨p, q⟩ he
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
      obtain ⟨h6, h7, h8⟩ := Finset.mem_offDiag.1 h4
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h6
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h7
      refine ⟨(x, y), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
        ⟨hx, hy, fun h => h8 (congrArg f h)⟩, ?_⟩), rfl⟩
      have h9 : dist x y / δ ≤ ρ / δ := by rw [← hd]; exact h5
      exact (div_le_div_iff_of_pos_right hδ).1 h9
    · intro e _
      rw [hd, one_div_div, mul_one_div]
  rw [h3] at h2
  have h4 : 4 * (Q.card : ℝ) * ρ / δ ^ 2 = 4 * Q.card * (ρ / δ) / δ := by
    field_simp
  rw [h4, le_div_iff₀ hδ, mul_comm]
  exact h2

end Lax363997Proofs
