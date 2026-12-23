import Lax363997.LongMembers
import Lax363997.SmallSpread
import Lax363997.WeightedInequality
import Lax363997Proofs.Scaling

/-!
# Hereditary patterns in sets of small spread
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.ClosePairs Real

open Classical in
/-- The bound for the members of diameter larger than `m² diam P / (4 π n Δ²)`. -/
lemma card_long_ge_aux (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    h * ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      (((𝓛.family P).filter fun L =>
        ((P.card / g : ℕ) : ℝ) ^ 2 * diam P / (4 * π * P.card * spread P ^ 2) < diam L).card : ℝ) := by
  rcases Nat.eq_zero_or_pos (P.card / g) with hm | hm
  · rw [hm]
    simp
  have hcard : 2 ≤ P.card := by
    have h1 : P.card / g * g ≤ P.card := Nat.div_mul_le_self _ _
    have h2 : 1 * 2 ≤ P.card / g * g := Nat.mul_le_mul hm h𝓛.1
    omega
  have hD : 0 < diam P := diam_pos hcard
  have hδ : 0 < minDist P := minDist_pos hcard
  have hn : (0 : ℝ) < P.card := by
    exact_mod_cast (by omega : 0 < P.card)
  have hmR : (0 : ℝ) < ((P.card / g : ℕ) : ℝ) := by exact_mod_cast hm
  have hπ := pi_pos
  -- the choice of `ρ`
  have hρeq : ((P.card / g : ℕ) : ℝ) ^ 2 * diam P / (4 * π * P.card * spread P ^ 2) =
      ((P.card / g : ℕ) : ℝ) ^ 2 * minDist P ^ 2 / (4 * π * P.card * diam P) := by
    unfold spread
    field_simp
  have hE := energy_le (Q := P) hδ (fun p hp q hq hpq => minDist_le_dist hp hq hpq)
    (ρ := ((P.card / g : ℕ) : ℝ) ^ 2 * minDist P ^ 2 / (4 * π * P.card * diam P)) (by positivity)
  have h5 := Lax363997.LongMembers.card_long_ge 𝓛 h𝓛 hP (Finset.empty_subset P) (by simpa using hm)
    (ρ := ((P.card / g : ℕ) : ℝ) ^ 2 * minDist P ^ 2 / (4 * π * P.card * diam P)) (by positivity)
  rw [Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero, sub_zero] at h5
  rw [hρeq]
  set m : ℝ := ((P.card / g : ℕ) : ℝ) with hmdef
  set n : ℝ := (P.card : ℝ) with hndef
  set D := diam P with hDdef
  set δ := minDist P with hδdef
  set ρ : ℝ := m ^ 2 * δ ^ 2 / (4 * π * n * D) with hρdef
  have hρpos : 0 < ρ := by positivity
  have h6 : 4 * n * ρ / δ ^ 2 = m ^ 2 / (π * D) := by
    rw [hρdef]
    field_simp
  have h7 : h * ρ * (m ^ 2 / (π * D)) ≤ h * ρ * (2 * m ^ 2 / (π * D) - energy ρ P) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [h6] at hE
    have h8 : 2 * m ^ 2 / (π * D) = m ^ 2 / (π * D) + m ^ 2 / (π * D) := by ring
    linarith
  have h9 : h * m ^ 4 / (4 * π ^ 2 * n * spread P ^ 2) = h * ρ * (m ^ 2 / (π * D)) := by
    unfold spread
    rw [← hDdef, ← hδdef, hρdef]
    field_simp
  rw [h9]
  refine h7.trans (h5.trans ?_)
  exact_mod_cast Finset.card_le_card fun L hL => by
    obtain ⟨h10, -, h11⟩ := Finset.mem_filter.1 hL
    exact Finset.mem_filter.2 ⟨h10, h11⟩

/--
---
conclusion: Lax363997.SmallSpread.card_ge
---
The bound for the members of large diameter is applied with $Z=\emptyset$ and
$\rho=\lfloor n/g\rfloor^2\operatorname{diam}(P)/(4\pi n\Delta^2)$. After scaling the smallest distance is $1$, and
$E_\rho(P)\le4n\rho$.
-/
theorem SmallSpread.card_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    h * ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      ((𝓛.family P).card : ℝ) := by
  classical
  refine (card_long_ge_aux 𝓛 h𝓛 hP).trans ?_
  exact_mod_cast Finset.card_filter_le _ _

/--
---
conclusion: Lax363997.SmallSpread.card_long_ge
---
The bound for the members of large diameter is applied as in the proof of the first statement.
-/
theorem SmallSpread.card_long_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    h * ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      (((𝓛.family P).filter fun L =>
        ((P.card / g : ℕ) : ℝ) ^ 2 * diam P / (4 * π * P.card * spread P ^ 2) < diam L).card : ℝ) :=
  card_long_ge_aux 𝓛 h𝓛 hP

/--
---
conclusion: Lax363997.SmallSpread.card_ge_div_spread
---
Every member has diameter at least $\operatorname{diam}(P)/\Delta$, so every term of the weighted sum is at most
$\Delta$.
-/
theorem SmallSpread.card_ge_div_spread (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    2 * h / π * ((P.card / g : ℕ) : ℝ) ^ 2 / spread P ≤ ((𝓛.family P).card : ℝ) := by
  rcases lt_or_ge P.card 2 with hcard | hcard
  · have h1 : P.card / g = 0 := Nat.div_eq_of_lt (hcard.trans_le h𝓛.1)
    rw [h1]
    simp
  have hD : 0 < diam P := diam_pos hcard
  have hδ : 0 < minDist P := minDist_pos hcard
  have hΔ : 0 < spread P := div_pos hD hδ
  rw [div_le_iff₀ hΔ]
  refine (Lax363997.WeightedInequality.sum_diam_div_diam_ge 𝓛 h𝓛 hP).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun L hL => ?_
  have hLP := 𝓛.subset_of_mem P hP L hL
  have hL2 := 𝓛.two_le_card P hP L hL
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hL2
  refine div_le_div_of_nonneg_left hD.le hδ ?_
  exact (minDist_le_dist (hLP hp) (hLP hq) hpq).trans (dist_le_diam hp hq)

end Lax363997Proofs
