import Lax363997.PointSets

/-!
---
title: Many monochromatic polygons in dense sets
type: corollary
---
Let $c$, $r\ge3$ and $s$ be integers such that every sufficiently large point set coloured with $c$ colours
determines a monochromatic $r$-gon with at most $s$ interior points. Then for every $\alpha$ there is an
$\varepsilon>0$ such that every sufficiently large $\alpha$-dense set of $n$ points coloured with $c$ colours
determines at least $\varepsilon n^2$ monochromatic $r$-gons with at most $s$ interior points. The $r$-gons need
not be convex, and the statement is also true for convex $r$-gons.

The formal statement covers both cases, and similar ones. The kind of polygon is given by a relation
$R$, where $R(T,A)$ means that $A$ is the interior of a polygon of this kind with vertex set $T$. The only
property which is needed is that the interior is contained in the convex hull of the vertices. Polygons are
counted by their vertex sets.
-/

namespace Lax363997.MonochromaticPolygons

open Lax363997.PointSets

open Classical in
/-- The number of sets `T` of `r` points of `P` of the same colour which are the vertex set of a polygon with at
most `s` points of `P` in its interior. Here `R T A` means that `A` is the interior of a polygon with vertex
set `T`. -/
noncomputable def numPolygons {C : Type*} (R : Finset Plane → Set Plane → Prop) (χ : Plane → C)
    (r s : ℕ) (P : Finset Plane) : ℕ :=
  (P.powerset.filter fun T : Finset Plane => T.card = r ∧ (∀ x ∈ T, ∀ y ∈ T, χ x = χ y) ∧
    ∃ A, R T A ∧ (P.filter fun p => p ∈ A).card ≤ s).card

/-- If every large point set with `c` colours determines a monochromatic `r`-gon with at most `s` interior
points, then large `α`-dense sets of `n` points with `c` colours determine at least `ε n²` of them. -/
axiom many_polygons {c r s : ℕ} (hr : 3 ≤ r) (R : Finset Plane → Set Plane → Prop)
    (hR : ∀ T A, R T A → A ⊆ convexHull ℝ (T : Set Plane))
    (hex : ∃ g, ∀ (χ : Plane → Fin c) (Q : Finset Plane), GeneralPosition Q → g ≤ Q.card →
      0 < numPolygons R χ r s Q) (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ (χ : Plane → Fin c) (P : Finset Plane), GeneralPosition P →
      n₀ ≤ P.card → IsDense α P → ε * (P.card : ℝ) ^ 2 ≤ numPolygons R χ r s P

end Lax363997.MonochromaticPolygons
