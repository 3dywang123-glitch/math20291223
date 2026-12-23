import Lax219221.Averages
import Lax219221.Position
import Lax219221.Restriction
import Lax219221.Signatures
import Lax219221Proofs.Hole
import Lax219221Proofs.Coeffs

/-!
# Averages over the lattice lines

The points of a lattice line `P + i v`, `v = (a, b)`, `a = 2^r (2 n + 1) > 0`, are displaced like
the points `(i, F_τ(x + i a))`; see (8) in the paper. Here these functions are described by signatures,
and the average of `U_t L_t` over the residues of `x` and `n` is computed.
-/

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.Position Lax219221.Restriction Lax219221.Signatures
open Finset Polynomial

theorem lexPos_mul {d e : ℕ → ℤ} {a : ℤ} (ha : 0 < a) (h' : ∀ n, d n = a * e n) :
    LexPos d ↔ LexPos e := by
  refine exists_congr fun n => ?_
  refine and_congr (forall₂_congr fun m _ => ?_) ?_
  · rw [h', mul_eq_zero, or_iff_right ha.ne']
  · rw [h', mul_pos_iff_of_pos_left ha]

/--
---
conclusion: Lax219221.Restriction.above_line
---
The factor $2n+1$ of the difference changes the determinant by a positive factor. The case $r>0$ is reduced to $r-1$ by passing to the restriction to the
parity class of $x$: the levels are shifted by one, and the pairs of merged levels change.
-/
theorem above_line_proof (K : Kind) (τ : Signature) (x : ℤ) (r : ℕ) {n : ℤ} (hn : 0 ≤ n) (i k j : ℤ) :
    Above K τ (x + i * (2 ^ r * (2 * n + 1))) (x + k * (2 ^ r * (2 * n + 1)))
      (x + j * (2 ^ r * (2 * n + 1))) ↔ Above (Kind.next^[r] K) (τ.restrict x r n) i k j := by
  induction r generalizing K τ x with
  | zero =>
    refine lexPos_mul (a := 2 * n + 1) (by omega) fun m => ?_
    have e : ∀ i, Lax219221.Signatures.coeff (τ.restrict x 0 n) K m i =
        Lax219221.Signatures.coeff τ K m (x + i * (2 ^ 0 * (2 * n + 1))) := fun i => by
      cases K <;> cases m <;> simp [Lax219221.Signatures.coeff, Signature.restrict]
    simp only [Function.iterate_zero, id, D, e]; ring
  | succ r ih =>
    have e : τ.restrict x (r + 1) n = (τ.half x).restrict 0 r n := by
      ext l i
      simp only [Signature.restrict, Signature.half_s]
      rw [show r + 1 + l = r + l + 1 by ring]; congr 1; rw [pow_succ]; ring
    have e2 : ∀ i : ℤ, x + i * (2 ^ (r + 1) * (2 * n + 1)) =
        x + 2 * (0 + i * (2 ^ r * (2 * n + 1))) := fun i => by rw [pow_succ]; ring
    rw [e, Function.iterate_succ_apply, ← ih, e2, e2, e2, above_half]

/--
---
conclusion: Lax219221.Restriction.below_line
---
This is the first statement for the signature $-\tau$.
-/
theorem below_line_proof (K : Kind) (τ : Signature) (x : ℤ) (r : ℕ) {n : ℤ} (hn : 0 ≤ n) (i k j : ℤ) :
    Below K τ (x + i * (2 ^ r * (2 * n + 1))) (x + k * (2 ^ r * (2 * n + 1)))
      (x + j * (2 ^ r * (2 * n + 1))) ↔ Below (Kind.next^[r] K) (τ.restrict x r n) i k j := by
  rw [← above_neg, above_line K τ.neg x r hn, ← above_neg]; rfl

theorem next_iterate (r : ℕ) : Kind.next^[r] .F = if r % 2 = 0 then .F else .G := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · rw [if_pos h, if_neg (by omega)]; rfl
    · rw [if_neg (by omega), if_pos (by omega)]; rfl

/-- Equation (15): the average of `U_t L_t` over the lattice lines with `v₂(a) = r`. The number
`x = c + 2^r y` runs through a residue class modulo `2^r`, and the average is the same for each of
these classes. -/
theorem line_average (τ : Signature) (r : ℕ) (c : ℤ) {t : ℕ} (ht : 0 < t) :
    Mean₂ (fun y n => P (Kind.next^[r] .F) (τ.restrict (c + 2 ^ r * y) r n) t)
      (Avg (if r % 2 = 0 then .F else .G) t) := by
  rw [next_iterate]
  refine (hasAvg_iff.1 (hasAvg_Avg _ ht) (τ.restrict c r 0)).congr fun y n => ?_
  congr 1
  ext l i
  rw [line_s]
  simp only [Signature.restrict]
  congr 1; ring

end Lax219221Proofs
