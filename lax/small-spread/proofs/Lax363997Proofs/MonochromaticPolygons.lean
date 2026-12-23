import Lax363997.MonochromaticPolygons
import Lax363997Proofs.Dense
import Lax363997Proofs.Patterns

/-!
# Many monochromatic polygons in dense sets
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.MonochromaticPolygons Real

/--
---
conclusion: Lax363997.MonochromaticPolygons.many_polygons
---
The vertex sets of the monochromatic $r$-gons with at most $s$ interior points form a hereditary pattern, because
a polygon is contained in the convex hull of its vertices.
-/
theorem MonochromaticPolygons.many_polygons {c r s : ℕ} (hr : 3 ≤ r)
    (R : Finset Plane → Set Plane → Prop)
    (hR : ∀ T A, R T A → A ⊆ convexHull ℝ (T : Set Plane))
    (hex : ∃ g, ∀ (χ : Plane → Fin c) (Q : Finset Plane), GeneralPosition Q → g ≤ Q.card →
      0 < numPolygons R χ r s Q) (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ (χ : Plane → Fin c) (P : Finset Plane), GeneralPosition P →
      n₀ ≤ P.card → IsDense α P → ε * (P.card : ℝ) ^ 2 ≤ numPolygons R χ r s P := by
  obtain ⟨g, hg⟩ := hex
  have hπ := pi_pos
  have h2 : (0 : ℝ) < 2 * (max g 2 : ℕ) := by
    have : 2 ≤ max g 2 := le_max_right _ _
    exact_mod_cast (by omega : 0 < 2 * max g 2)
  refine ⟨1 / (4 * π ^ 2 * (2 * (max g 2 : ℕ)) ^ 4 * (α ^ 2 + 1)), by positivity, max g 2,
    fun χ P hP hcard hα => ?_⟩
  exact card_ge_of_dense (h := 1) (polygons χ r s (by omega) R hR)
    ⟨le_max_right _ _, le_rfl, fun Q hQ hQg =>
      hg χ Q hQ ((le_max_left _ _).trans hQg.ge)⟩ hP hcard hα

end Lax363997Proofs
