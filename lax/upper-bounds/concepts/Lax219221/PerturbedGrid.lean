import Lax219221.LatticePolygons
import Lax219221.Position
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed

/-!
---
title: The perturbed grid
type: proposition
---
Consider the grid of the lattice points $(x,y)$ with $0\le x<K$ and $0\le y<L$, and let $\tau$, $\tau'$ be
signatures. We move the point $(x,y)$ to
$$\bigl(x+\varepsilon'F_{\tau'}(y),\ y+\varepsilon F_\tau(x)\bigr),$$
where $\delta>0$ is sufficiently small, then $\varepsilon>0$ is sufficiently small in terms of $\delta$, and
finally $\varepsilon'>0$ is sufficiently small in terms of $\delta$ and $\varepsilon$. For $K=L=m$ and $\tau'=\tau$ the set of these
points is called $P_m$.

(a) The points are in general position, and they are moved by as little as we like.

(b) Three lattice points which do not lie on a line keep their orientation.

(c) For three points on a non-vertical lattice line, the middle one is moved to the upper side of the
other two if and only if its first coordinate lies above the first coordinates of the other two,
with respect to $F_\tau$. For three points on a vertical line the same is true for the second coordinates,
the function $F_{\tau'}$ and the right-hand side.

(d) The perturbed grid has no holes with more than six vertices.

In the formal text a condition holds `ForSmall` $\delta,\varepsilon,\varepsilon'$ if it holds for all sufficiently small
$\delta>0$, all $\varepsilon>0$ which are sufficiently small in terms of $\delta$, and all $\varepsilon'>0$ which are
sufficiently small in terms of $\delta$ and $\varepsilon$.
-/

namespace Lax219221.PerturbedGrid

open Lax219221.PointSets Lax219221.Signatures Lax219221.Position Lax219221.LatticePolygons
open Filter Topology

/-- The grid with `K` columns and `L` rows. -/
noncomputable def grid (K L : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico 0 (K : ℤ) ×ˢ Finset.Ico 0 (L : ℤ)

/-- The point to which the lattice point `A = (x, y)` is moved:
`(x + ε' F_τ'(y), y + ε F_τ(x))`. -/
noncomputable def pert (τ τ' : Signature) (δ ε ε' : ℝ) (A : ℤ × ℤ) : Plane :=
  !₂[(A.1 : ℝ) + ε' * fn .F τ' δ A.2, (A.2 : ℝ) + ε * fn .F τ δ A.1]

/-- The perturbed grid with `K` columns and `L` rows. -/
noncomputable def points (K L : ℕ) (τ τ' : Signature) (δ ε ε' : ℝ) : Finset Plane :=
  (grid K L).image (pert τ τ' δ ε ε')

/-- The condition `P δ ε ε'` holds if `δ > 0` is sufficiently small, `ε > 0` is sufficiently small
in terms of `δ`, and `ε' > 0` is sufficiently small in terms of `δ` and `ε`. -/
def ForSmall (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ ε' in 𝓝[>] (0 : ℝ), P δ ε ε'

/-- Twice the signed area of the triangle `A B C`. It is positive if and only if `C` lies on the
left-hand side of the line from `A` to `B`. -/
def cr (A B C : Plane) : ℝ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

/-- (a) The perturbed grid consists of `K L` points in general position. -/
axiom generalPosition (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
  GeneralPosition (points K L τ τ' δ ε ε') ∧ (points K L τ τ' δ ε ε').card = K * L

/-- (a) The points are moved by less than any given number `η > 0`. -/
axiom moved_little (K L : ℕ) (τ τ' : Signature) {η : ℝ} (hη : 0 < η) : ForSmall fun δ ε ε' =>
  ∀ A ∈ grid K L, dist (pert τ τ' δ ε ε' A) (lp A) < η

/-- (b) Three points which do not lie on a line keep their orientation. -/
axiom orientation (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
  ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, 0 < o A B C →
    0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C)

/-- (c) Three points `A, B, C`, from left to right, on a non-vertical lattice line: `B` is moved
to the upper side of `A C` if and only if it lies above, with respect to `F_τ`. -/
axiom position (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
  ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, o A B C = 0 → A.1 < B.1 → B.1 < C.1 →
    (0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' C) (pert τ τ' δ ε ε' B) ↔
      Above .F τ A.1 B.1 C.1) ∧
    (0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) ↔
      Below .F τ A.1 B.1 C.1)

/-- (c) Three points `A, B, C`, from below, on a vertical lattice line: `B` is moved to the
right-hand side of `A C` if and only if it lies above, with respect to `F_τ'`. -/
axiom position_vertical (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
  ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, A.1 = B.1 → B.1 = C.1 → A.2 < B.2 →
    B.2 < C.2 →
    (0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) ↔
      Above .F τ' A.2 B.2 C.2) ∧
    (0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' C) (pert τ τ' δ ε ε' B) ↔
      Below .F τ' A.2 B.2 C.2)

/-- (d) There are no holes with more than six vertices. -/
axiom no_large_holes (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
  ∀ k, 7 ≤ k → numHoles k (points K L τ τ' δ ε ε') = 0

end Lax219221.PerturbedGrid
