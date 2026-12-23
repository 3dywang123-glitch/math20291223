import Spread.Main
import Spread.Packing

/-!
# Theorem 9: sets of small spread
-/

open Real

namespace Spread

lemma minDist_pos {P : Finset Plane} (hP : 2 ≤ P.card) : 0 < minDist P := by
  unfold minDist
  rw [Finset.infsep_pos_iff_nontrivial, Finset.nontrivial_coe]
  exact Finset.one_lt_card_iff_nontrivial.1 hP

lemma minDist_le_dist {P : Finset Plane} {p q : Plane} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    minDist P ≤ dist p q :=
  Set.infsep_le_dist_of_mem (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq

open Classical in
/-- **Theorem 9**, in the stronger form mentioned after its proof in the paper: only the members
of diameter larger than `m² diam P / (4 π n Δ²)` are counted. -/
theorem theorem_9_long (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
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
  have h5 := theorem_5 𝓛 h𝓛 hP (Finset.empty_subset P) (by simpa using hm)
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

/-- **Theorem 9.** Let `𝓛` be a hereditary pattern of type `(g, h)` and let `P` be a set of `n`
points with spread `Δ`. Then `|𝓛(P)| ≥ h ⌊n / g⌋⁴ / (4 π² n Δ²)`. -/
theorem theorem_9 (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    h * ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      ((𝓛.family P).card : ℝ) := by
  classical
  refine (theorem_9_long 𝓛 h𝓛 hP).trans ?_
  exact_mod_cast Finset.card_filter_le _ _

/-- The remark after Theorem 9: `|𝓛(P)| ≥ (2 h / π) ⌊n / g⌋² / Δ`. -/
theorem card_ge_div_spread (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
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
  refine (theorem_4 𝓛 h𝓛 hP).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun L hL => ?_
  have hLP := 𝓛.subset_of_mem P hP L hL
  have hL2 := 𝓛.two_le_card P hP L hL
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hL2
  refine div_le_div_of_nonneg_left hD.le hδ ?_
  exact (minDist_le_dist (hLP hp) (hLP hq) hpq).trans (dist_le_diam hp hq)

end Spread
