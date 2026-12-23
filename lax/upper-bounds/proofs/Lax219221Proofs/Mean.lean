import Lax219221.Averages
import Lax219221.OpenPairs
import Lax219221.Signatures
import Lax219221Proofs.Block

/-!
# Averages over residues (Lemma 8)

The paper averages over all pairs `(x, v)` of residues modulo `2^R`. For the one-line holes this
comes down to the average over `x` and over odd `a = 2 n + 1`, see `HasAvg` below.
-/

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.OpenPairs Lax219221.Signatures
open Polynomial Finset

theorem C_two : (C 2 : ℚ[X]) = 2 := map_ofNat C 2

theorem Mean₂.const (m : ℚ[X]) : Mean₂ (fun _ _ => m) m :=
  ⟨0, fun R _ S _ => by simp [mul_assoc, C_two]⟩

theorem Mean₂.congr {f g : ℕ → ℕ → ℚ[X]} {m : ℚ[X]} (h : Mean₂ f m) (e : ∀ x n, g x n = f x n) :
    Mean₂ g m := by
  have : g = f := by funext x n; exact e x n
  rwa [this]

theorem Mean₂.add {f g : ℕ → ℕ → ℚ[X]} {m m' : ℚ[X]} (h : Mean₂ f m) (h' : Mean₂ g m') :
    Mean₂ (fun x n => f x n + g x n) (m + m') := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨max a b, fun R hR S hS => ?_⟩
  simp only [sum_add_distrib]
  rw [ha R (le_trans (le_max_left _ _) hR) S (le_trans (le_max_left _ _) hS),
    hb R (le_trans (le_max_right _ _) hR) S (le_trans (le_max_right _ _) hS), mul_add]

/-- Average over the two parity classes of `x`, in any order. -/
theorem Mean₂.split_x {f : ℕ → ℕ → ℚ[X]} {m m' : ℚ[X]} {d : ℕ} (hd : d < 2)
    (h : Mean₂ (fun x n => f (2 * x + d) n) m) (h' : Mean₂ (fun x n => f (2 * x + (1 - d)) n) m') :
    Mean₂ f (C (1 / 2) * (m + m')) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨max a b + 1, fun R hR S hS => ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have e1 := ha R (by omega) S (by omega)
  have e2 := hb R (by omega) S (by omega)
  have e3 : ∑ x ∈ range (2 ^ (R + 1)), ∑ n ∈ range (2 ^ S), f x n =
      ∑ x ∈ range (2 ^ R), ∑ n ∈ range (2 ^ S), f (2 * x + d) n +
      ∑ x ∈ range (2 ^ R), ∑ n ∈ range (2 ^ S), f (2 * x + (1 - d)) n := by
    rw [pow_succ', sum_range_two_mul]
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · simp
    · simp [add_comm]
  rw [e3, e1, e2, ← mul_add, ← mul_assoc, ← C_mul]
  congr 2; ring

theorem half_add_self (E : ℚ[X]) : C (1 / 2) * (E + E) = E := by
  rw [← two_mul, ← mul_assoc, ← C_two, ← C_mul]; norm_num

theorem Mean₂.both {f : ℕ → ℕ → ℚ[X]} {m : ℚ[X]}
    (h : ∀ c < 2, Mean₂ (fun x n => f (2 * x + c) n) m) : Mean₂ f m := by
  rw [← half_add_self m]
  exact Mean₂.split_x (d := 0) (by norm_num) (h 0 (by norm_num)) (h 1 (by norm_num))

/-- Average over the two parity classes of `n`; the order may depend on `x`. -/
theorem Mean₂.split_n {f : ℕ → ℕ → ℚ[X]} {m m' : ℚ[X]} {d : ℕ → ℕ} (hd : ∀ x, d x < 2)
    (h : Mean₂ (fun x n => f x (2 * n + d x)) m)
    (h' : Mean₂ (fun x n => f x (2 * n + (1 - d x))) m') :
    Mean₂ f (C (1 / 2) * (m + m')) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨max a b + 1, fun R hR S hS => ?_⟩
  obtain ⟨S, rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  have e1 := ha R (by omega) S (by omega)
  have e2 := hb R (by omega) S (by omega)
  have e3 : ∀ x, ∑ n ∈ range (2 ^ (S + 1)), f x n =
      ∑ n ∈ range (2 ^ S), f x (2 * n + d x) + ∑ n ∈ range (2 ^ S), f x (2 * n + (1 - d x)) := by
    intro x
    rw [pow_succ', sum_range_two_mul]
    obtain h | h : d x = 0 ∨ d x = 1 := by have := hd x; omega
    · simp [h]
    · simp [h, add_comm]
  simp only [e3, sum_add_distrib]
  rw [e1, e2, ← mul_add, ← mul_assoc, ← C_mul]
  congr 2; ring

/-- The average of `tail`. -/
noncomputable def tailMean (E : ℕ) : ℚ[X] :=
  1 + (∑ e ∈ range E, C ((1 / 2 : ℚ) ^ e) * X) + ∑ e ∈ Ico 1 E, C ((1 / 2 : ℚ) ^ e) * X ^ 2

open Classical in
theorem sum_InK (ρ : Signature) {e S : ℕ} (h : e ≤ S) (Y : ℚ[X]) :
    (∑ n ∈ range (2 ^ S), if InK (ρ.shift n) e 0 then Y else 0) =
      C (2 ^ S : ℚ) * (C ((1 / 2 : ℚ) ^ e) * Y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have : ∀ n : ℕ, InK (ρ.shift n) e 0 ↔ InK ρ e n := fun n => by rw [inK_shift, add_zero]
  simp only [this]
  rw [← sum_filter, sum_const, count_InK, nsmul_eq_mul, ← mul_assoc, ← C_mul]
  congr 1
  rw [pow_add, mul_right_comm, ← mul_pow]
  norm_num [C_two]

theorem sum_tail (ρ : Signature) {E S : ℕ} (h : E ≤ S) :
    ∑ n ∈ range (2 ^ S), tail (ρ.shift n) E = C (2 ^ S : ℚ) * tailMean E := by
  classical
  simp only [tail, sum_add_distrib]
  rw [sum_comm, sum_comm (t := Ico 1 E),
    sum_congr rfl fun e he => sum_InK ρ (show e ≤ S by have := mem_range.1 he; omega) _,
    sum_congr rfl fun e he => sum_InK ρ (show e ≤ S by have := (mem_Ico.1 he).2; omega) _,
    ← mul_sum, ← mul_sum, tailMean]
  simp [mul_add, C_two]

/-- The signs at the two ends are independent. -/
theorem Mean₂.tail_mul (ρ : ℕ → Signature) (β : Signature) (E : ℕ) :
    Mean₂ (fun x n => tail ((ρ x).shift n) E * tail (β.shift x) E) (tailMean E ^ 2) := by
  refine ⟨E, fun R hR S hS => ?_⟩
  simp only [← sum_mul, sum_tail _ hS]
  rw [← mul_sum, sum_tail _ hR, C_mul]; ring

end Lax219221Proofs

namespace Lax219221.Averages.Mean₂
export Lax219221Proofs.Mean₂ (const congr add split_x both split_n tail_mul)
end Lax219221.Averages.Mean₂

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.OpenPairs Lax219221.Signatures
open Polynomial Finset

/-- The signature `i ↦ τ_l(x + i (2 n + 1))`; that is, `τ^{x,a}` with `a = 2 n + 1`. -/
def Signature.line (τ : Signature) (x n : ℕ) : Signature := τ.restrict x 0 n

end Lax219221Proofs

namespace Lax219221.Signatures.Signature
export Lax219221Proofs.Signature (line)
end Lax219221.Signatures.Signature

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.OpenPairs Lax219221.Signatures
open Polynomial Finset

theorem line_s (τ : Signature) (x n l : ℕ) (i : ℤ) :
    (τ.line x n).s l i = τ.s l (x + i * (2 * n + 1)) := by
  simp [Signature.line, Signature.restrict]

theorem line_neg (τ : Signature) (x n : ℕ) : τ.neg.line x n = (τ.line x n).neg := rfl

end Lax219221Proofs
