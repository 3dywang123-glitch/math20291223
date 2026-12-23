import Lax363997.EmptyHexagon
import Lax363997.EmptyPentagon
import Lax363997.ManyHoles
import Lax363997.SmallSpread
import Lax363997Proofs.Patterns

/-!
# Many 5-holes and 6-holes in sets of small spread
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Real

/-- If every set of `g` points has a `k`-hole, then every set of `n`
points with spread `Δ` has at least `⌊n / g⌋⁴ / (4 π² n Δ²)` of them. -/
lemma numHoles_ge {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g)
    (hex : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = g → ∃ H, IsHole k Q H)
    {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles k P := by
  have h := Lax363997.SmallSpread.card_ge (holes k hk) (holes_isOfType hk hg hex) hP
  rw [Nat.cast_one, one_mul] at h
  exact h

/--
---
conclusion: Lax363997.ManyHoles.five_holes
---
The $5$-holes form a hereditary pattern of type $(10,1)$.
-/
theorem ManyHoles.five_holes {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 5 P :=
  numHoles_ge (by norm_num) (by norm_num)
    (fun _ hQ h => Lax363997.EmptyPentagon.exists_five_hole hQ h) hP

/--
---
conclusion: Lax363997.ManyHoles.six_holes
---
The $6$-holes form a hereditary pattern of type $(30,1)$.
-/
theorem ManyHoles.six_holes {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 30 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 6 P :=
  numHoles_ge (by norm_num) (by norm_num)
    (fun _ hQ h => Lax363997.EmptyHexagon.exists_six_hole hQ h) hP

end Lax363997Proofs
