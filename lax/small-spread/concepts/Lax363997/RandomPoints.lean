import Lax363997.HereditaryPatterns
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
---
title: Hereditary patterns in random point sets
type: proposition
---
Let $\mu$ be a probability measure on the plane which is absolutely continuous with respect to the Lebesgue
measure, and let $g\ge2$. There is a constant $\kappa>0$ such that for all sufficiently large $n$ the
following holds. If $P$ is a set of $n$ independent $\mu$-random points and $\mathcal L$ is a hereditary pattern of
type $(g,h)$, which may depend on the random points, then the expectation of $|\mathcal L(P)|$ is at
least $\kappa n^2$. In particular, this holds for coloured sets and for every colouring, which may depend on $P$.

If $|\mathcal L(P)|$ is not measurable, the expectation stands for the lower integral, that is, for
the supremum of the expectations of all measurable functions which are at most $|\mathcal L(P)|$.
-/

namespace Lax363997.RandomPoints

open Lax363997.PointSets Lax363997.HereditaryPatterns MeasureTheory

open Classical in
/-- The expected number of members of `𝓛(P)` is at least `κ n²` if `P` is the set of `n` independent
`μ`-random points `x 0, …, x (n - 1)` and `n` is large. -/
axiom expectation_ge (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {g : ℕ}
    (hg : 2 ≤ g) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (h : ℕ) (𝓛 : (Fin n → Plane) → HereditaryPattern),
      (∀ x, (𝓛 x).IsOfType g h) →
        ENNReal.ofReal (κ * (n : ℝ) ^ 2) ≤
          ∫⁻ x, (((𝓛 x).family (Finset.univ.image x)).card : ENNReal)
            ∂(Measure.pi fun _ : Fin n => μ)

end Lax363997.RandomPoints
