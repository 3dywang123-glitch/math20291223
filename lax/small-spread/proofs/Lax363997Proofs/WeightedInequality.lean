import Lax363997.WeightedInequality
import Lax363997Proofs.MainInequality

/-!
# The weighted inequality for hereditary patterns
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.ClosePairs Real

/--
---
conclusion: Lax363997.WeightedInequality.sum_diam_div_diam_ge
---
The set $P$ is cut into strips of $g$ points in every direction. A member of diameter $d$ lies in a strip of width
$w$ only for a proportion of order $w/d$ of all directions.
-/
theorem WeightedInequality.sum_diam_div_diam_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    2 * h / π * ((P.card / g : ℕ) : ℝ) ^ 2 ≤ ∑ L ∈ 𝓛.family P, diam P / diam L := by
  classical
  rcases Nat.eq_zero_or_pos (P.card / g) with hm | hm
  · rw [hm]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun L _ => div_nonneg (diam_nonneg _) (diam_nonneg _)
  · have hmain := main_inequality (Z := ∅) (hereditaryOn_of_isOfType h𝓛 hP) h𝓛.1 (Finset.empty_subset P)
      (by simpa using hm) 0
    have hfilter : (𝓛.family P).filter (fun L => L ⊆ P \ ∅ ∧ 0 < diam L) = 𝓛.family P := by
      refine Finset.filter_true_of_mem fun L hL => ⟨?_, diam_pos (𝓛.two_le_card P hP L hL)⟩
      rw [Finset.sdiff_empty]
      exact 𝓛.subset_of_mem P hP L hL
    have henergy : energy 0 (P \ ∅) = 0 := by
      unfold energy
      rw [Finset.filter_false_of_mem, Finset.sum_empty, zero_div]
      intro x hx
      exact not_le.2 (dist_pos.2 (Finset.mem_offDiag.1 hx).2.2)
    rw [hfilter, henergy, Finset.sdiff_empty, Finset.card_empty] at hmain
    simpa using hmain

end Lax363997Proofs
