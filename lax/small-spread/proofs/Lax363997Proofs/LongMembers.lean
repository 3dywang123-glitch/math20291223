import Lax363997.LongMembers
import Lax363997Proofs.MainInequality

/-!
# The number of members of large diameter
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.ClosePairs Real

open Classical in
/--
---
conclusion: Lax363997.LongMembers.card_long_ge
---
A strip which contains a member of diameter at most $\rho$ contains a pair of points at distance at most
$\rho$. The contribution of these pairs is estimated by $E_\rho(Q)$.
-/
theorem LongMembers.card_long_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) {Z : Finset Plane} (hZP : Z ⊆ P)
    (hZ : Z.card < P.card / g) {ρ : ℝ} (hρ : 0 < ρ) :
    h * ρ * (2 * (((P.card / g : ℕ) : ℝ) - Z.card) ^ 2 / (π * diam (P \ Z)) - energy ρ (P \ Z)) ≤
      (((𝓛.family P).filter fun L => L ⊆ P \ Z ∧ ρ < diam L).card : ℝ) := by
  have hmain := main_inequality (hereditaryOn_of_isOfType h𝓛 hP) h𝓛.1 hZP hZ ρ
  have hQcard : 2 ≤ (P \ Z).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hZP
    have h2 : P.card / g * 2 ≤ P.card :=
      (Nat.mul_le_mul_left _ h𝓛.1).trans (Nat.div_mul_le_self _ _)
    omega
  have hDpos : 0 < diam (P \ Z) := diam_pos hQcard
  -- every member in the sum has diameter larger than `ρ`
  have hsum : ∑ L ∈ 𝓛.family P with L ⊆ P \ Z ∧ ρ < diam L, diam (P \ Z) / diam L ≤
      ((𝓛.family P).filter fun L => L ⊆ P \ Z ∧ ρ < diam L).card * (diam (P \ Z) / ρ) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun L hL => ?_
    exact div_le_div_of_nonneg_left hDpos.le hρ (Finset.mem_filter.1 hL).2.2.le
  set N : ℝ := (((𝓛.family P).filter fun L => L ⊆ P \ Z ∧ ρ < diam L).card : ℝ) with hN
  set D := diam (P \ Z) with hD
  set E := energy ρ (P \ Z) with hE
  set s : ℝ := ((P.card / g : ℕ) : ℝ) - Z.card with hs
  have h1 : 2 * h / π * s ^ 2 - h * (D * E) ≤ N * (D / ρ) := by linarith
  have h2 : (h : ℝ) * ρ * (2 * s ^ 2 / (π * D) - E) =
      (2 * h / π * s ^ 2 - h * (D * E)) * (ρ / D) := by
    field_simp
  have h3 : N * (D / ρ) * (ρ / D) = N := by
    field_simp
  rw [h2, ← h3]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

end Lax363997Proofs
