import Lax219221.OpenPairs
import Lax219221.Signatures
import Lax219221Proofs.Open
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Abel

/-!
# Residue classes and signs

A uniformly distributed residue modulo `2^S` has independent uniform signs. We only need this in the form of
the following sums.
-/

namespace Lax219221Proofs

open Lax219221.OpenPairs Lax219221.Signatures
open Finset

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, f (2 * i) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    abel

open Classical in
/-- Among `2^S` consecutive numbers there are `2^(S-e)` elements of `K_e`. -/
theorem count_InK (τ : Signature) (e d : ℕ) :
    ((range (2 ^ (e + d))).filter fun n : ℕ => InK τ e n).card = 2 ^ d := by
  rw [card_filter]
  induction e generalizing τ with
  | zero => simp [inK_zero]
  | succ e ih =>
    rw [show 2 ^ (e + 1 + d) = 2 * 2 ^ (e + d) by ring, sum_range_two_mul]
    have h0 : ∀ i : ℕ, InK τ (e + 1) ((2 * i : ℕ) : ℤ) ↔ τ.s 0 0 = -1 ∧ InK (τ.half 0) e i := by
      intro i
      have := inK_succ_half τ e 0 i
      rw [zero_add] at this
      exact_mod_cast this
    have h1 : ∀ i : ℕ, InK τ (e + 1) ((2 * i + 1 : ℕ) : ℤ) ↔
        τ.s 0 1 = -1 ∧ InK (τ.half 1) e i := by
      intro i
      rw [show ((2 * i + 1 : ℕ) : ℤ) = 1 + 2 * (i : ℤ) by push_cast; ring]
      exact inK_succ_half τ e 1 i
    simp only [h0, h1]
    have h2 : τ.s 0 1 = -τ.s 0 0 := τ.s0_neg (by norm_num)
    rcases τ.sign 0 0 with h | h
    · simp [h2, h, ih]
    · simp [h2, h, ih]

end Lax219221Proofs
