import Lax363997.PointSets

/-!
---
title: The numbers of 3-holes and 4-holes in dense sets
type: corollary
---
For every $\alpha$ there is an $\varepsilon>0$ such that every sufficiently large $\alpha$-dense set of $n$ points
in general position has at least $(1+\varepsilon)n^2$ $3$-holes and at least
$(\frac12+\varepsilon)n^2$ $4$-holes.
-/

namespace Lax363997.DenseSetsSmallHoles

open Lax363997.PointSets

/-- Large `α`-dense sets of `n` points have at least `(1 + ε) n²` `3`-holes and at least
`(1 / 2 + ε) n²` `4`-holes, where `ε > 0` depends only on `α`. -/
axiom three_and_four_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Plane, GeneralPosition P → n₀ ≤ P.card →
      IsDense α P →
        (1 + ε) * (P.card : ℝ) ^ 2 ≤ numHoles 3 P ∧
          (1 / 2 + ε) * (P.card : ℝ) ^ 2 ≤ numHoles 4 P

end Lax363997.DenseSetsSmallHoles
