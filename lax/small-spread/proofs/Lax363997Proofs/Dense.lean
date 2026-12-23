import Lax363997.SmallSpread
import Lax363997Proofs.Basic
import Mathlib.Tactic

/-!
# Hereditary patterns in dense sets
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Real

lemma dense_aux {n m K Δ α : ℝ} (hn : 0 < n) (hK : 0 < K) (hnm : n ≤ K * m) (hΔ : 0 < Δ)
    (h : Δ ≤ α * √n) :
    1 / (4 * π ^ 2 * K ^ 4 * (α ^ 2 + 1)) * n ^ 2 ≤ m ^ 4 / (4 * π ^ 2 * n * Δ ^ 2) := by
  have hπ := pi_pos
  have h1 : Δ ^ 2 ≤ α ^ 2 * n := by
    calc Δ ^ 2 ≤ (α * √n) ^ 2 := pow_le_pow_left₀ hΔ.le h 2
      _ = α ^ 2 * n := by rw [mul_pow, sq_sqrt hn.le]
  have h2 : n ^ 4 ≤ K ^ 4 * m ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hn.le hnm 4
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc n ^ 2 * (4 * π ^ 2 * n * Δ ^ 2) ≤ n ^ 2 * (4 * π ^ 2 * n * (α ^ 2 * n)) := by gcongr
    _ = 4 * π ^ 2 * α ^ 2 * n ^ 4 := by ring
    _ ≤ 4 * π ^ 2 * (α ^ 2 + 1) * (K ^ 4 * m ^ 4) := by
        gcongr
        linarith
    _ = m ^ 4 * (4 * π ^ 2 * K ^ 4 * (α ^ 2 + 1)) := by ring

/-- Every existence theorem gives a quadratic lower bound for dense sets: an `α`-dense set of
`n ≥ g` points contains at least `ε n²` members of a hereditary pattern of type `(g, h)`,
where `ε > 0` depends only on `g` and `α`. -/
lemma card_ge_of_dense (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h) {α : ℝ}
    {P : Finset Plane} (hP : GeneralPosition P) (hgP : g ≤ P.card)
    (hα : spread P ≤ α * √P.card) :
    1 / (4 * π ^ 2 * (2 * g) ^ 4 * (α ^ 2 + 1)) * (P.card : ℝ) ^ 2 ≤ (𝓛.family P).card := by
  have hg : 2 ≤ g := h𝓛.1
  have hcard : 2 ≤ P.card := hg.trans hgP
  have hn : (0 : ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hgR : (0 : ℝ) < 2 * g := by exact_mod_cast (by omega : 0 < 2 * g)
  have hΔ : 0 < spread P := div_pos (diam_pos hcard) (minDist_pos hcard)
  have hm : 1 ≤ P.card / g := (Nat.one_le_div_iff (by omega)).2 hgP
  have hnm : P.card ≤ 2 * g * (P.card / g) := by
    have h1 := Nat.div_add_mod P.card g
    have h2 := Nat.mod_lt P.card (by omega : g > 0)
    have h3 : g * 1 ≤ g * (P.card / g) := Nat.mul_le_mul_left g hm
    calc P.card = g * (P.card / g) + P.card % g := h1.symm
      _ ≤ g * (P.card / g) + g * (P.card / g) := by omega
      _ = 2 * g * (P.card / g) := by ring
  have hnm' : (P.card : ℝ) ≤ 2 * g * ((P.card / g : ℕ) : ℝ) := by exact_mod_cast hnm
  refine (dense_aux hn hgR hnm' hΔ hα).trans (le_trans ?_ (Lax363997.SmallSpread.card_ge 𝓛 h𝓛 hP))
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast h𝓛.2.1
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact le_mul_of_one_le_left (by positivity) hh

end Lax363997Proofs
