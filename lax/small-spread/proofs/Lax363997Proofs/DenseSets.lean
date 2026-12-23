import Lax363997.DenseSets
import Lax363997.ManyHoles
import Lax363997Proofs.Dense

/-!
# Dense sets have quadratically many 5-holes and 6-holes
-/

namespace Lax363997Proofs

open Lax363997.PointSets Real

lemma dense_const_pos (α : ℝ) {g : ℕ} [NeZero g] : 0 < 1 / (4 * π ^ 2 * (2 * (g : ℝ)) ^ 4 * (α ^ 2 + 1)) := by
  have h1 := pi_pos
  have h2 : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  positivity

/-- For a dense set of `n ≥ g` points the bound `⌊n / g⌋⁴ / (4 π² n Δ²)` is of order `n²`. -/
lemma dense_bound {g : ℕ} (hg : 2 ≤ g) {α : ℝ} {P : Finset Plane} (hgP : g ≤ P.card)
    (hα : IsDense α P) :
    1 / (4 * π ^ 2 * (2 * (g : ℝ)) ^ 4 * (α ^ 2 + 1)) * (P.card : ℝ) ^ 2 ≤
      ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) := by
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
  exact dense_aux hn hgR hnm' hΔ hα

/--
---
conclusion: Lax363997.DenseSets.five_holes
---
If $\Delta\le\alpha\sqrt n$, then the lower bound for the number of $5$-holes in sets of small spread is at least a
positive constant times $n^2$.
-/
theorem DenseSets.five_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Plane, GeneralPosition P → n₀ ≤ P.card →
      IsDense α P → ε * (P.card : ℝ) ^ 2 ≤ numHoles 5 P :=
  ⟨_, dense_const_pos α, 10, fun _ hP hcard hα =>
    (dense_bound (by norm_num) hcard hα).trans (Lax363997.ManyHoles.five_holes hP)⟩

/--
---
conclusion: Lax363997.DenseSets.six_holes
---
If $\Delta\le\alpha\sqrt n$, then the lower bound for the number of $6$-holes in sets of small spread is at least a
positive constant times $n^2$.
-/
theorem DenseSets.six_holes (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Plane, GeneralPosition P → n₀ ≤ P.card →
      IsDense α P → ε * (P.card : ℝ) ^ 2 ≤ numHoles 6 P :=
  ⟨_, dense_const_pos α, 30, fun _ hP hcard hα =>
    (dense_bound (by norm_num) hcard hα).trans (Lax363997.ManyHoles.six_holes hP)⟩

end Lax363997Proofs
