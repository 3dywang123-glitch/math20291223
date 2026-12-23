import Spread.Core

/-!
# Theorem 4 and Theorem 5

The statements use only the definitions in `Spread.Defs`.
-/

open Real

namespace Spread

lemma GeneralPosition.subset {P Q : Finset Plane} (hP : GeneralPosition P) (hQ : Q ⊆ P) :
    GeneralPosition Q :=
  fun a ha b hb c hc => hP a (hQ ha) b (hQ hb) c (hQ hc)

lemma HereditaryPattern.IsOfType.hereditaryOn {𝓛 : HereditaryPattern} {g h : ℕ}
    (h𝓛 : 𝓛.IsOfType g h) {P : Finset Plane} (hP : GeneralPosition P) :
    HereditaryOn 𝓛.family P g h where
  subset_of_mem Q hQ := 𝓛.subset_of_mem Q (hP.subset hQ)
  two_le_card Q hQ := 𝓛.two_le_card Q (hP.subset hQ)
  hereditary K hK P' hP' := 𝓛.hereditary P hP K hK P' hP'
  type Q hQ := h𝓛.2.2 Q (hP.subset hQ)

/-- **Theorem 4.** Let `𝓛` be a hereditary pattern of type `(g, h)`, let `P` be a point set
and `m = ⌊|P| / g⌋`. Then
`∑_{L ∈ 𝓛(P)} diam P / diam L ≥ (2 h / π) m²`. -/
theorem theorem_4 (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    2 * h / π * ((P.card / g : ℕ) : ℝ) ^ 2 ≤ ∑ L ∈ 𝓛.family P, diam P / diam L := by
  classical
  rcases Nat.eq_zero_or_pos (P.card / g) with hm | hm
  · rw [hm]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun L _ => div_nonneg (diam_nonneg _) (diam_nonneg _)
  · have hmain := main_inequality (Z := ∅) (h𝓛.hereditaryOn hP) h𝓛.1 (Finset.empty_subset P)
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

open Classical in
/-- **Theorem 5.** Let `𝓛` be a hereditary pattern of type `(g, h)`, let `P` be a point set
and `m = ⌊|P| / g⌋`. Let `Z ⊆ P` be a set of `z < m` points, possibly empty, and `Q = P \ Z`.
Then for every `ρ > 0` the number of members `L ∈ 𝓛(P)` with `L ⊆ Q` and `diam L > ρ` is at least
`h ρ (2 (m - z)² / (π diam Q) - E_ρ(Q))`. -/
theorem theorem_5 (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) {Z : Finset Plane} (hZP : Z ⊆ P)
    (hZ : Z.card < P.card / g) {ρ : ℝ} (hρ : 0 < ρ) :
    h * ρ * (2 * (((P.card / g : ℕ) : ℝ) - Z.card) ^ 2 / (π * diam (P \ Z)) - energy ρ (P \ Z)) ≤
      (((𝓛.family P).filter fun L => L ⊆ P \ Z ∧ ρ < diam L).card : ℝ) := by
  have hmain := main_inequality (h𝓛.hereditaryOn hP) h𝓛.1 hZP hZ ρ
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

end Spread
