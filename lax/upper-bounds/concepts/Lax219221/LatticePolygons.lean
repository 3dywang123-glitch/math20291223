import Lax219221.PointSets
import Mathlib.Analysis.Convex.Topology

/-!
---
title: Lattice polygons without interior lattice points
type: lemma
---
Let $S\subset\mathbb Z^2$ be a finite set such that no lattice point lies in the interior of
$\operatorname{conv}S$. Then $S$ lies on a line, or on two parallel lattice lines with no lattice point
strictly between them, or $\operatorname{conv}S$ is a triangle whose sides contain exactly one lattice point
each in their relative interiors, and $S$ is contained in its boundary.

In the formal text the lattice points on two consecutive lines are written as $A+iv+hw$ with
$h\in\{0,1\}$, where $v,w$ is a basis of $\mathbb Z^2$ with determinant $1$. The triangle has the vertices
$A$, $A+2v$ and $A+2w$. The case of one line is contained in the case of two lines.

The assumption is only needed for the triangles and the quadrilaterals with vertices in $S$: no lattice
point lies in the interior of a triangle with vertices in $S$, and no lattice point lies strictly between
two points of $S$ if $S$ has points on both sides of the line through them. In this form the lemma is used
for the holes of a perturbed grid.
-/

namespace Lax219221.LatticePolygons

open Lax219221.PointSets

/-- Twice the signed area of a triangle of lattice points. -/
def o (A B C : ℤ × ℤ) : ℤ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- The determinant of two integer vectors. -/
def det (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

/-- The lattice point `A + c v + h w`. -/
def co (A v w : ℤ × ℤ) (c h : ℤ) : ℤ × ℤ := (A.1 + c * v.1 + h * w.1, A.2 + c * v.2 + h * w.2)

/-- `S` lies on two consecutive parallel lattice lines. -/
def TwoLines (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ A v w : ℤ × ℤ, det v w = 1 ∧ ∀ z ∈ S, ∃ i h : ℤ, (h = 0 ∨ h = 1) ∧ z = co A v w i h

/-- `S` consists of the vertices of a lattice triangle of area `2` with one lattice point in the
interior of each side, and of some of these three points. -/
def ThreeLines (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ A v w : ℤ × ℤ, det v w = 1 ∧ co A v w 0 0 ∈ S ∧ co A v w 2 0 ∈ S ∧ co A v w 0 2 ∈ S ∧
    ∀ z ∈ S, ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ 2 ∧ z = co A v w i j

/-- `q` is a lattice point strictly between `A` and `B`. -/
def Btw (A B q : ℤ × ℤ) : Prop :=
  ∃ v w : ℤ × ℤ, det v w = 1 ∧ ∃ i s : ℤ, 0 < i ∧ i < s ∧ q = co A v w i 0 ∧ B = co A v w s 0

/-- The assumption for the triangles and the quadrilaterals with vertices in `S`. -/
structure Thin (S : Finset (ℤ × ℤ)) : Prop where
  /-- No lattice point lies in the interior of a triangle with vertices in `S`. -/
  tri : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ∀ q : ℤ × ℤ, 0 < o A B q → 0 < o B C q → 0 < o C A q → False
  /-- No lattice point lies strictly between two points of `S` if there are points of `S` on both
  sides of the line through them. -/
  side : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ∀ D ∈ S, ∀ q, Btw A B q → 0 < o A B C → 0 < o B A D → False

/-- A lattice point as a point of the plane. -/
noncomputable def lp (A : ℤ × ℤ) : Plane := !₂[(A.1 : ℝ), (A.2 : ℝ)]

/-- The lemma, under the assumption for triangles and quadrilaterals. -/
axiom classify {S : Finset (ℤ × ℤ)} (hS : Thin S) (h2 : 2 ≤ S.card) : TwoLines S ∨ ThreeLines S

/-- The lemma: no lattice point lies in the interior of the convex hull of `S`. -/
axiom twoLines_or_threeLines {S : Finset (ℤ × ℤ)}
    (hS : ∀ q : ℤ × ℤ, lp q ∉ interior (convexHull ℝ (lp '' (S : Set (ℤ × ℤ))))) :
    TwoLines S ∨ ThreeLines S

end Lax219221.LatticePolygons
