import Lax363997.PointSets

/-!
---
title: Dense sets have quadratically many 5-holes and 6-holes
type: corollary
---
For every $\alpha$ there is an $\varepsilon>0$ such that every sufficiently large $\alpha$-dense set of $n$
points in general position has at least $\varepsilon n^2$ $5$-holes and at least $\varepsilon n^2$ $6$-holes.
-/

namespace Lax363997.DenseSets

open Lax363997.PointSets

/-- Large `α`-dense sets of `n` points have at least `ε n²` `5`-holes, where `ε > 0` depends only
on `α`. -/
axiom five_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Plane, GeneralPosition P → n₀ ≤ P.card →
      IsDense α P → ε * (P.card : ℝ) ^ 2 ≤ numHoles 5 P

/-- Large `α`-dense sets of `n` points have at least `ε n²` `6`-holes, where `ε > 0` depends only
on `α`. -/
axiom six_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Plane, GeneralPosition P → n₀ ≤ P.card →
      IsDense α P → ε * (P.card : ℝ) ^ 2 ≤ numHoles 6 P

end Lax363997.DenseSets
