import Lax219221.HoleNumbers
import Lax219221.PointSets
import Lax219221.RemovingPoints
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Subsets with a given number of points

If an extreme point is removed from a finite set, then no new hole arises. Hence every set of `m`
points contains a set of `n ≤ m` points with at most as many `k`-holes, for all `k` at once.
-/

namespace Lax219221Proofs

open Lax219221.HoleNumbers (h)
open Lax219221.PointSets (Plane GeneralPosition numHoles)
open Finset

theorem GeneralPosition.subset {P Q : Finset Plane} (h : GeneralPosition P) (hQ : Q ⊆ P) :
    GeneralPosition Q := fun a ha b hb c hc =>
  h a (hQ ha) b (hQ hb) c (hQ hc)

end Lax219221Proofs

namespace Lax219221.PointSets.GeneralPosition
export Lax219221Proofs.GeneralPosition (subset)
end Lax219221.PointSets.GeneralPosition

namespace Lax219221Proofs

open Lax219221.HoleNumbers (h)
open Lax219221.PointSets (Plane GeneralPosition numHoles)
open Finset

theorem exists_extreme {P : Finset Plane} (h : P.Nonempty) :
    ∃ p ∈ P, p ∉ convexHull ℝ (((P : Set Plane) \ {p})) := by
  have hc : IsCompact (convexHull ℝ (P : Set Plane)) := P.finite_toSet.isCompact_convexHull ℝ
  have hne : (convexHull ℝ (P : Set Plane)).Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, subset_convexHull ℝ _ (mem_coe.2 hx)⟩
  obtain ⟨p, hp⟩ := hc.extremePoints_nonempty hne
  refine ⟨p, by exact_mod_cast extremePoints_convexHull_subset hp, fun h2 => ?_⟩
  have h3 := ((convex_convexHull ℝ _).mem_extremePoints_iff_mem_diff_convexHull_diff.1 hp).2
  exact h3 (convexHull_mono (Set.diff_subset_diff_left (subset_convexHull ℝ _)) h2)

open Classical in
theorem numHoles_erase {P : Finset Plane} {p : Plane}
    (hp : p ∉ convexHull ℝ (((P : Set Plane) \ {p}))) (k : ℕ) :
    numHoles k (P.erase p) ≤ numHoles k P := by
  refine card_le_card fun H hH => ?_
  obtain ⟨-, h2, h3, h4, h5⟩ := mem_filter.1 hH
  have h6 := h2.trans (erase_subset _ _)
  refine mem_filter.2 ⟨mem_powerset.2 h6, h6, h3, h4, fun q hq hqc => ?_⟩
  by_cases e : q = p
  · subst e
    have h7 : (H : Set Plane) ⊆ (P : Set Plane) \ {q} := fun x hx => by
      have := mem_erase.1 (h2 (mem_coe.1 hx))
      exact ⟨mem_coe.2 this.2, this.1⟩
    exact absurd (convexHull_mono h7 hqc) hp
  · exact h5 q (mem_erase.2 ⟨e, hq⟩) hqc

/--
---
conclusion: Lax219221.RemovingPoints.exists_subset
---
The removed point is an extreme point of the convex hull, so it does not lie in the convex hull of the other points. Hence a hole of the smaller
set is a hole of the original set. This step is repeated $d$ times.
-/
theorem exists_subset_proof (d : ℕ) {P : Finset Plane} (hP : GeneralPosition P) {n : ℕ}
    (h : P.card = n + d) :
    ∃ Q ⊆ P, GeneralPosition Q ∧ Q.card = n ∧ ∀ k, numHoles k Q ≤ numHoles k P := by
  classical
  induction d generalizing P with
  | zero => exact ⟨P, subset_rfl, hP, h, fun _ => le_rfl⟩
  | succ d ih =>
    obtain ⟨p, hp, hp'⟩ := exists_extreme (P := P) (card_pos.1 (by omega))
    obtain ⟨Q, h1, h2, h3, h4⟩ := ih (hP.subset (erase_subset p P)) (by rw [card_erase_of_mem hp]; omega)
    exact ⟨Q, h1.trans (erase_subset _ _), h2, h3, fun k => (h4 k).trans (numHoles_erase hp' k)⟩

end Lax219221Proofs
