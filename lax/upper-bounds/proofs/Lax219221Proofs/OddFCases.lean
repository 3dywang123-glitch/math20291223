import Lax219221.OneLineHoles
import Lax219221.Signatures
import Lax219221Proofs.OddF

/-!
# Proposition 12: the explicit chains
-/

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Signatures
open Polynomial Finset

variable {τ : Signature} {t : ℤ}

/-- Closes a goal about explicit heights: split into residue classes, then linear arithmetic. -/
macro "heights3" : tactic => `(tactic| (
  intro k g k1 k2 k3 k4
  rcases k3 with ⟨k3, k5⟩ | ⟨k3, k5⟩ | ⟨k3, k5⟩ | ⟨k3, k5⟩ <;> subst k5 <;> omega))
macro "heights4" : tactic => `(tactic| (
  intro z g z1 z2 z3 z4 z5 z6 z7 z8
  rcases z3 with ⟨z3, z9⟩ | ⟨z3, z9⟩ | ⟨z3, z9⟩ | ⟨z3, z9⟩ <;> subst z9 <;> omega))

/-- Case `(l, h) = (-3, 3)`: two vertices. -/
theorem U_m3_3_two (ht : t % 2 = 1) (H : Heights τ t (-3) 3) {a b : ℤ} (h0 : 0 < a)
    (ha : a % 4 = 2) (hb : (b - t) % 4 = 2) (a1 : 3 * a < t) (a2 : t < 3 * a + 12)
    (b1 : 3 * b < 2 * t) (b2 : 2 * t < 3 * b + 12) (h1 : 2 * a < b) (h2 : 2 * b < a + t) :
    U .F τ t = (1 + X) ^ 2 := by
  refine U_pair ht H ((H a).2.1 ha) ((H b).2.2.2 hb) (by omega) (by omega) (by omega) ?_ ?_
  · heights3
  · heights4

/-- Case `(l, h) = (-3, 3)`: one vertex, in the class of `t + 2`. -/
theorem U_m3_3_b (ht : t % 2 = 1) (H : Heights τ t (-3) 3) {a b : ℤ} (h0 : 0 < b)
    (ha : a % 4 = 2) (hb : (b - t) % 4 = 2) (a1 : 3 * a < t) (a2 : t < 3 * a + 12)
    (b1 : 3 * b < 2 * t) (b2 : 2 * t < 3 * b + 12) (h1 : 2 * a < b) (h2 : a + t < 2 * b) :
    U .F τ t = 1 + X := by
  refine U_single ht H ((H a).2.1 ha) ((H b).2.2.2 hb) (by omega) (by omega) ?_ ?_
  · heights3
  · heights4

/-- Case `(l, h) = (-3, 3)`: one vertex, in the class of `2`. -/
theorem U_m3_3_a (ht : t % 2 = 1) (H : Heights τ t (-3) 3) {a b : ℤ} (h0 : 0 < a)
    (ha : a % 4 = 2) (hb : (b - t) % 4 = 2) (a1 : 3 * a < t) (a2 : t < 3 * a + 12)
    (b1 : 3 * b < 2 * t) (b2 : 2 * t < 3 * b + 12) (h1 : b < 2 * a) (h2 : 2 * b < a + t) :
    U .F τ t = 1 + X := by
  refine U_single ht H ((H b).2.2.2 hb) ((H a).2.1 ha) (by omega) (by omega) ?_ ?_
  · heights3
  · heights4

/-- Case `(l, h) = (-1, 3)`: two vertices. -/
theorem U_m1_3_two (ht : t % 2 = 1) (H : Heights τ t (-1) 3) {b : ℤ} (h0 : 0 < b)
    (hb : (b - t) % 4 = 2) (b1 : 2 * b < t - 4) (b2 : t < 2 * b + 8) :
    U .F τ t = (1 + X) ^ 2 := by
  refine U_pair ht H ((H b).2.2.2 hb) ((H (t - 4)).2.2.1 (by omega)) (by omega) (by omega)
    (by omega) ?_ ?_
  · heights3
  · heights4

/-- Case `(l, h) = (-1, 3)`: one vertex. -/
theorem U_m1_3_one (ht : t % 2 = 1) (H : Heights τ t (-1) 3) {b : ℤ} (h0 : 0 < b)
    (hb : (b - t) % 4 = 2) (b1 : 2 * b < t) (b2 : t - 4 < 2 * b) :
    U .F τ t = 1 + X := by
  refine U_single ht H ((H (t - 4)).2.2.1 (by omega)) ((H b).2.2.2 hb) (by omega) (by omega) ?_ ?_
  · heights3
  · heights4

/-- Case `(l, h) = (-3, 1)`: two vertices. -/
theorem U_m3_1_two (ht : t % 2 = 1) (h7 : 7 ≤ t) (H : Heights τ t (-3) 1) {a : ℤ} (h0 : 0 < a)
    (ha : a % 4 = 2) (a1 : 2 * a < t - 4) (a2 : t < 2 * a + 8) :
    U .F τ t = (1 + X) ^ 2 := by
  refine U_pair ht H ((H a).2.1 ha) ((H (t - 4)).2.2.1 (by omega)) (by omega) (by omega)
    (by omega) ?_ ?_
  · heights3
  · heights4

/-- Case `(l, h) = (-3, 1)`: one vertex. -/
theorem U_m3_1_one (ht : t % 2 = 1) (h7 : 5 ≤ t) (H : Heights τ t (-3) 1) {a : ℤ} (h0 : 0 < a)
    (ha : a % 4 = 2) (a1 : 2 * a < t) (a2 : t - 4 < 2 * a) :
    U .F τ t = 1 + X := by
  refine U_single ht H ((H (t - 4)).2.2.1 (by omega)) ((H a).2.1 ha) (by omega) (by omega) ?_ ?_
  · heights3
  · heights4

end Lax219221Proofs
