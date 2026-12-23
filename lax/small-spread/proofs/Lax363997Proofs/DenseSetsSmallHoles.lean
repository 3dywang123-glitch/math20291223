import Lax363997.DenseSetsSmallHoles
import Lax363997Proofs.Dense
import Lax363997Proofs.GeneratedHoles

/-!
# The numbers of 3-holes and 4-holes in dense sets
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.GeneratedHoles Real

/--
---
conclusion: Lax363997.DenseSetsSmallHoles.three_and_four_holes
---
The generated $3$-holes and the generated $4$-holes form hereditary patterns of the types $(10,1)$ and $(10,2)$. So a
dense set has quadratically many of them, and the identities give the result.
-/
theorem DenseSetsSmallHoles.three_and_four_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Plane, GeneralPosition P → n₀ ≤ P.card →
      IsDense α P →
        (1 + ε) * (P.card : ℝ) ^ 2 ≤ numHoles 3 P ∧
          (1 / 2 + ε) * (P.card : ℝ) ^ 2 ≤ numHoles 4 P := by
  set c : ℝ := 1 / (4 * π ^ 2 * (2 * (10 : ℕ)) ^ 4 * (α ^ 2 + 1)) with hc
  have hc0 : 0 < c := by
    have := pi_pos
    positivity
  refine ⟨c / 2, by positivity, max 10 ⌈10 / c⌉₊, fun P hP hcard hα => ?_⟩
  have h10 : 10 ≤ P.card := (le_max_left _ _).trans hcard
  have hn : 10 / c ≤ P.card :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hcard)
  have hn' : 10 * (P.card : ℝ) ≤ c * (P.card : ℝ) ^ 2 := by
    rw [div_le_iff₀ hc0] at hn
    have h0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    nlinarith
  have h3 := card_ge_of_dense generated₃ generated₃_isOfType hP h10 hα
  have h4 := card_ge_of_dense generated₄ generated₄_isOfType hP h10 hα
  rw [← hc] at h3 h4
  have hv : (0 : ℝ) ≤ numVertices P := Nat.cast_nonneg _
  rw [card_generated₃] at h3
  rw [card_generated₄] at h4
  rw [Lax363997.GeneratedHoles.three_holes hP (by omega), Lax363997.GeneratedHoles.four_holes hP (by omega)]
  constructor <;> nlinarith

end Lax363997Proofs
