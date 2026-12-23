import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Definitions

This file contains every definition which is needed to read the statement of Theorem 1
(`Planar.main_theorem` in `Main.lean`), apart from the four constants, which are defined in
`Final.lean` and estimated there. Nothing is proved here.
-/

namespace Planar

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A finite set of points of the plane is in *general position*
if no three of its points lie on a line. -/
def GeneralPosition (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

/-- `H` is a *`k`-hole* of `P`: it consists of `k` points of `P` in convex position, and its
convex hull contains no other point of `P`. -/
def IsHole (k : ℕ) (P H : Finset Plane) : Prop :=
  H ⊆ P ∧ H.card = k ∧ ConvexIndependent ℝ (fun p : H => (p : Plane)) ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (H : Set Plane) → p ∈ H

open Classical in
/-- `X_k(P)`: the number of `k`-holes of `P`. -/
noncomputable def numHoles (k : ℕ) (P : Finset Plane) : ℕ :=
  (P.powerset.filter (IsHole k P)).card

/-- `h_k(n)`: the smallest number of `k`-holes of a set of `n` points in general position. -/
noncomputable def h (k n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n ∧ numHoles k P = m}

end Planar
