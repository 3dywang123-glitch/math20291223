import Lax363997.AlmostEmptyTriangle
import Lax363997.EmptyPentagon
import Lax363997.MonochromaticTriangles
import Lax363997.SmallSpread
import Lax363997Proofs.Patterns
import Mathlib.Combinatorics.Pigeonhole

/-!
# Many monochromatic triangles with few interior points
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.ColouredSets Real

/-- If every set of `g` points determines a monochromatic triangle with at most `s` interior points, then there are
at least `⌊n / g⌋⁴ / (4 π² n Δ²)` of them. -/
lemma numTriangles_ge {C : Type*} (χ : Plane → C) {s g : ℕ} (hg : 2 ≤ g)
    (hex : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = g → 0 < numTriangles χ s Q)
    {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numTriangles χ s P := by
  have h := Lax363997.SmallSpread.card_ge (g := g) (h := 1) (monochromatic χ 3 s (by norm_num))
    ⟨hg, le_rfl, fun Q hQ hcard => hex Q hQ hcard⟩ hP
  rw [Nat.cast_one, one_mul] at h
  exact h

open Classical in
lemma numTriangles_pos_of_subset {C : Type*} (χ : Plane → C) {s : ℕ} {Q T : Finset Plane} (hTQ : T ⊆ Q)
    (h3 : T.card = 3) (hmono : ∀ x ∈ T, ∀ y ∈ T, χ x = χ y)
    (hint : (Q.filter fun p => p ∈ convexHull ℝ (T : Set Plane) ∧ p ∉ T).card ≤ s) :
    0 < numTriangles χ s Q :=
  Finset.card_pos.2 ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTQ, h3, hmono, hint⟩⟩

lemma three_le_card {C : Type*} {χ : Plane → C} {s : ℕ} {Q : Finset Plane}
    (h : 0 < numTriangles χ s Q) : 3 ≤ Q.card := by
  classical
  obtain ⟨T, hT⟩ := Finset.card_pos.1 h
  obtain ⟨hTQ, h3, -⟩ := Finset.mem_filter.1 hT
  exact h3.ge.trans (Finset.card_le_card (Finset.mem_powerset.1 hTQ))

/-- Among ten points with two colours there is a monochromatic triangle without interior points, because three vertices
of a `5`-hole have the same colour. -/
lemma numTriangles_pos (χ : Plane → Fin 2) {Q : Finset Plane} (hQ : GeneralPosition Q)
    (h10 : Q.card = 10) : 0 < numTriangles χ 0 Q := by
  classical
  obtain ⟨H, hHQ, hcard, hconv, hempty⟩ := Lax363997.EmptyPentagon.exists_five_hole hQ h10
  obtain ⟨c, hc⟩ : ∃ c : Fin 2, 3 ≤ (H.filter fun x => χ x = c).card := by
    have h1 : (Finset.univ : Finset (Fin 2)).card * 2 < H.card := by simp [hcard]
    obtain ⟨c, -, h2⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := χ) (fun x _ => Finset.mem_univ (χ x)) h1
    exact ⟨c, h2⟩
  obtain ⟨T, hT, hT3⟩ := Finset.exists_subset_card_eq hc
  have hTH : T ⊆ H := hT.trans (Finset.filter_subset _ _)
  refine numTriangles_pos_of_subset χ (hTH.trans hHQ) hT3 ?_ ?_
  · intro x hx y hy
    rw [(Finset.mem_filter.1 (hT hx)).2, (Finset.mem_filter.1 (hT hy)).2]
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p hp ⟨hpT, hpn⟩
    have hpH : p ∈ H := hempty p hp (convexHull_mono (Finset.coe_subset.2 hTH) hpT)
    have key : ConvexIndependent ℝ ((↑) : ↥(H : Set Plane) → Plane) := hconv
    have hsub : (T : Set Plane) ⊆ (H : Set Plane) \ {p} := fun x hx =>
      ⟨Finset.mem_coe.2 (hTH (Finset.mem_coe.1 hx)), fun h => hpn (h ▸ Finset.mem_coe.1 hx)⟩
    exact convexIndependent_set_iff_notMem_convexHull_diff.1 key p (Finset.mem_coe.2 hpH)
      (convexHull_mono hsub hpT)

/--
---
conclusion: Lax363997.MonochromaticTriangles.two_colours
---
The monochromatic triangles without interior points form a hereditary pattern of type $(10,1)$, because three
vertices of a $5$-hole have the same colour.
-/
theorem MonochromaticTriangles.two_colours (χ : Plane → Fin 2) {P : Finset Plane}
    (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numTriangles χ 0 P :=
  numTriangles_ge χ (by norm_num) (fun _ hQ h => numTriangles_pos χ hQ h) hP

/--
---
conclusion: Lax363997.MonochromaticTriangles.many_triangles
---
The monochromatic triangles with at most $s$ interior points form a hereditary pattern of type $(g,1)$.
-/
theorem MonochromaticTriangles.many_triangles (c : ℕ) (hc : 2 ≤ c) :
    ∃ g : ℕ, 2 ≤ g ∧ ∀ (χ : Plane → Fin c) (P : Finset Plane), GeneralPosition P →
      ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
        numTriangles χ (interiorPoints c) P := by
  obtain ⟨g, hg⟩ := Lax363997.AlmostEmptyTriangle.exists_triangle c hc
  -- a set of at most one point contains no triangle
  have hg2 : 2 ≤ g := by
    by_contra hlt
    obtain ⟨Q, hcard⟩ : ∃ Q : Finset Plane, Q.card = g := by
      rcases Nat.lt_or_ge g 1 with h0 | h0
      · exact ⟨∅, by rw [Finset.card_empty]; omega⟩
      · exact ⟨{0}, by rw [Finset.card_singleton]; omega⟩
    have hQ : GeneralPosition Q := fun a ha b hb _ _ hab _ _ =>
      absurd (Finset.card_le_one.1 (by omega : Q.card ≤ 1) a ha b hb) hab
    have h1 := hg (fun _ => ⟨0, by omega⟩) Q hQ hcard
    have h2 := three_le_card h1
    omega
  exact ⟨g, hg2, fun χ P hP => numTriangles_ge χ hg2 (fun Q hQ h => hg χ Q hQ h) hP⟩

end Lax363997Proofs
