import Lax363997Proofs.Basic
import Mathlib.Tactic

/-!
# Examples of hereditary patterns

The `k`-holes, the monochromatic sets whose convex hull contains few other points, and the vertex sets of
monochromatic polygons with few interior points are hereditary patterns.
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns

open Classical in
/-- The `k`-holes form a hereditary pattern, because the convex hull of a subset of `P ∩ K`
is contained in `K`. -/
noncomputable def holes (k : ℕ) (hk : 2 ≤ k) : HereditaryPattern where
  family Q := Q.powerset.filter (IsHole k Q)
  subset_of_mem Q _ L hL := (Finset.mem_filter.1 hL).2.1
  two_le_card Q _ L hL := hk.trans_eq (Finset.mem_filter.1 hL).2.2.1.symm
  hereditary P _ K hK P' hP' L hL := by
    obtain ⟨hLP', hLcard, hLconv, hLempty⟩ := (Finset.mem_filter.1 hL).2
    have hP : ∀ x, x ∈ P' ↔ x ∈ P ∧ x ∈ K := fun x => Set.ext_iff.1 hP' x
    have hLP : L ⊆ P := fun x hx => ((hP x).1 (hLP' hx)).1
    refine Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 hLP, hLP, hLcard, hLconv, fun p hp hpL => ?_⟩
    have hpK : p ∈ K := convexHull_min (fun x hx => ((hP x).1 (hLP' hx)).2) hK hpL
    exact hLempty p ((hP p).2 ⟨hp, hpK⟩) hpL

/-- If every point set with `g` points has a `k`-hole, then the `k`-holes are of type `(g, 1)`. -/
lemma holes_isOfType {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g)
    (hex : ∀ Q, GeneralPosition Q → Q.card = g → ∃ H, IsHole k Q H) :
    (holes k hk).IsOfType g 1 := by
  classical
  refine ⟨hg, le_rfl, fun Q hQ hcard => ?_⟩
  obtain ⟨H, hH⟩ := hex Q hQ hcard
  exact Finset.card_pos.2 ⟨H, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hH.1, hH⟩⟩

open Classical in
/-- Coloured point sets: for a colouring `χ` of the plane, the monochromatic `k`-point subsets
of `P` whose convex hull contains at most `s` other points of `P` form a hereditary pattern. -/
noncomputable def monochromatic {C : Type*} (χ : Plane → C) (k s : ℕ) (hk : 2 ≤ k) :
    HereditaryPattern where
  family Q := Q.powerset.filter fun T => T.card = k ∧ (∀ x ∈ T, ∀ y ∈ T, χ x = χ y) ∧
    (Q.filter fun p => p ∈ convexHull ℝ (T : Set Plane) ∧ p ∉ T).card ≤ s
  subset_of_mem Q _ L hL := Finset.mem_powerset.1 (Finset.mem_filter.1 hL).1
  two_le_card Q _ L hL := hk.trans_eq (Finset.mem_filter.1 hL).2.1.symm
  hereditary P _ K hK P' hP' L hL := by
    obtain ⟨hLP', hLcard, hLmono, hLs⟩ := Finset.mem_filter.1 hL
    rw [Finset.mem_powerset] at hLP'
    have hP : ∀ x, x ∈ P' ↔ x ∈ P ∧ x ∈ K := fun x => Set.ext_iff.1 hP' x
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun x hx => ((hP x).1 (hLP' hx)).1,
      hLcard, hLmono, (Finset.card_le_card fun p hp => ?_).trans hLs⟩
    obtain ⟨hpP, hpL, hpn⟩ := Finset.mem_filter.1 hp
    have hpK : p ∈ K := convexHull_min (fun x hx => ((hP x).1 (hLP' hx)).2) hK hpL
    exact Finset.mem_filter.2 ⟨(hP p).2 ⟨hpP, hpK⟩, hpL, hpn⟩

open Classical in
/-- Monochromatic polygons. Here `R T A` means that `A` is the interior of a polygon with vertex
set `T`. The only property of polygons that is used is `hR`: the interior is contained in the
convex hull of the vertices. A set `T` of `r` points of `Q` of the same colour belongs to the
pattern if it is the vertex set of a polygon with at most `s` points of `Q` in its interior. -/
noncomputable def polygons {C : Type*} (χ : Plane → C) (r s : ℕ) (hr : 2 ≤ r)
    (R : Finset Plane → Set Plane → Prop)
    (hR : ∀ T A, R T A → A ⊆ convexHull ℝ (T : Set Plane)) : HereditaryPattern where
  family Q := Q.powerset.filter fun T => T.card = r ∧ (∀ x ∈ T, ∀ y ∈ T, χ x = χ y) ∧
    ∃ A, R T A ∧ (Q.filter fun p => p ∈ A).card ≤ s
  subset_of_mem Q _ L hL := Finset.mem_powerset.1 (Finset.mem_filter.1 hL).1
  two_le_card Q _ L hL := hr.trans_eq (Finset.mem_filter.1 hL).2.1.symm
  hereditary P _ K hK P' hP' L hL := by
    obtain ⟨hLP', hLcard, hLmono, A, hRA, hAs⟩ := Finset.mem_filter.1 hL
    rw [Finset.mem_powerset] at hLP'
    have hP : ∀ x, x ∈ P' ↔ x ∈ P ∧ x ∈ K := fun x => Set.ext_iff.1 hP' x
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun x hx => ((hP x).1 (hLP' hx)).1,
      hLcard, hLmono, A, hRA, (Finset.card_le_card fun p hp => ?_).trans hAs⟩
    obtain ⟨hpP, hpA⟩ := Finset.mem_filter.1 hp
    have hpK : p ∈ K := convexHull_min (fun x hx => ((hP x).1 (hLP' hx)).2) hK (hR L A hRA hpA)
    exact Finset.mem_filter.2 ⟨(hP p).2 ⟨hpP, hpK⟩, hpA⟩

end Lax363997Proofs
