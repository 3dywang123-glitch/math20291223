import Lax219221.Averages
import Lax219221.OpenPairs
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221Proofs.Average

/-!
# Proposition 14: the averages for powers of two, and the formula of the paper
-/

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.OpenPairs Lax219221.Signatures
open Lax219221.PowersOfTwo (Bmod)
open Polynomial Finset

/-- The average for `t = 2^(n+1)`, by recursion. -/
noncomputable def Epow : Kind → ℕ → ℚ[X]
  | _, 0 => 1 + X
  | K, n + 1 => Epow K.next n + C ((1 / 2 : ℚ) ^ (n + 1)) * ((1 + X) * (leaf K (n + 1) - 1))

theorem V_all_eq (K : Kind) {n : ℕ} {σ : Signature} (h : ∀ j ≤ n, σ.s j 0 = σ.s 0 0) :
    V K n σ = 1 + X := by
  induction n generalizing K σ with
  | zero => rfl
  | succ n ih =>
    rw [V, if_neg]
    · refine ih K.next fun j hj => ?_
      have h1 := h (j + 1) (by omega)
      have h2 := h (0 + 1) (by omega)
      simp only [Signature.half_s, mul_zero, add_zero]
      rw [h1, h2]
    · intro H
      have h1 := H 0 (by omega)
      have h2 := h (0 + 1) (by omega)
      rcases σ.sign 0 0 with h | h <;> omega

open Classical in
theorem V_succ (K : Kind) (n : ℕ) (σ : Signature) :
    V K (n + 1) σ = V K.next n (σ.half 0) +
      if ∀ j ≤ n, σ.s (j + 1) 0 = -σ.s 0 0 then (1 + X) * (leaf K (n + 1) - 1) else 0 := by
  rw [V]
  split_ifs with h
  · rw [V_all_eq K.next]
    · ring
    · intro j hj
      simp only [Signature.half_s, mul_zero, add_zero]
      rw [h j hj, h 0 (by omega)]
  · rw [add_zero]

theorem mean_V (K : Kind) (n : ℕ) (τ : Signature) :
    Mean₂ (fun x m => V K n (τ.line x m)) (Epow K n) := by
  classical
  induction n generalizing K τ with
  | zero => exact Mean₂.const _
  | succ n ih =>
    refine Mean₂.both fun c hc => ?_
    refine (((ih K.next (τ.half c))).add ?_).congr fun x m => by rw [V_succ, line_half]
    -- the condition says that `x` belongs to a class `K_(n+1)`
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Signature, ∀ x m,
        (∀ j ≤ n, (τ.line (2 * x + c) m).s (j + 1) 0 = -(τ.line (2 * x + c) m).s 0 0) ↔
          InK (ρ.shift x) (n + 1) 0 := by
      have e : ∀ x m, (τ.line (2 * x + c) m).s 0 0 = τ.s 0 c := fun x m => by
        rw [line_zero]; exact τ.s0_eq (by push_cast; omega)
      have e' : ∀ (x : ℕ) l, τ.s (l + 1) ((2 * x + c : ℕ) : ℤ) = τ.s (l + 1) (c + 2 * (x + 0)) :=
        fun x l => by congr 1; push_cast; ring
      rcases τ.sign 0 c with h | h
      · refine ⟨τ.half c, fun x m => ?_⟩
        rw [e, h]
        simp only [line_zero, InK, shift_s, Signature.half_s, Nat.lt_succ_iff, e']
      · refine ⟨(τ.half c).neg, fun x m => ?_⟩
        rw [e, h]
        simp only [line_zero, InK, shift_s, Signature.half_s, Signature.neg_s, Nat.lt_succ_iff, e',
          neg_inj, neg_neg]
    simp only [hρ]
    refine ⟨n + 1, fun R hR S hS => ?_⟩
    simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    rw [sum_InK ρ hR]
    simp [C_two]; ring

/-- Proposition 14, in recursive form. -/
theorem hasAvg_Epow_aux (K : Kind) (n : ℕ) : HasAvg K (2 ^ (n + 1)) (Epow K n) := fun τ =>
  (mean_V K n τ).congr fun x m => P_pow K _ n

/-- The formula of Proposition 14. -/
theorem Epow_eq (K : Kind) (n : ℕ) :
    Epow K n = (1 + X) * (C ((1 / 2 : ℚ) ^ n) +
      ∑ μ ∈ Ico 1 (n + 1), C ((1 / 2 : ℚ) ^ μ) * Bmod K (n + 1) μ) := by
  induction n generalizing K with
  | zero => simp [Epow]
  | succ n ih =>
    rw [Epow, ih, sum_Ico_succ_top (show 1 ≤ n + 1 by omega)]
    have h1 : ∀ μ, Bmod K.next (n + 1) μ = Bmod K (n + 1 + 1) μ := by
      intro μ
      have : (2 ≤ μ ∧ ((K.next = .F ∧ μ % 2 = (n + 1 - 1) % 2) ∨ (K.next = .G ∧ μ % 2 = (n + 1) % 2)))
          ↔ (2 ≤ μ ∧ ((K = .F ∧ μ % 2 = (n + 1 + 1 - 1) % 2) ∨
            (K = .G ∧ μ % 2 = (n + 1 + 1) % 2))) := by
        cases K <;> simp [Kind.next]
        intro _
        omega
      exact if_congr this rfl rfl
    have h2 : leaf K (n + 1) = Bmod K (n + 1 + 1) (n + 1) := by
      have : (K = .F ∧ 2 ≤ n + 1) ↔ (2 ≤ n + 1 ∧ ((K = .F ∧ (n + 1) % 2 = (n + 1 + 1 - 1) % 2) ∨
            (K = .G ∧ (n + 1) % 2 = (n + 1 + 1) % 2))) := by
        cases K <;> simp
        intro _
        omega
      exact if_congr this rfl rfl
    simp only [h1, h2]
    have h3 : (C ((1 / 2 : ℚ) ^ n) : ℚ[X]) = C ((1 / 2 : ℚ) ^ (n + 1)) + C ((1 / 2 : ℚ) ^ (n + 1)) := by
      rw [← C_add]; congr 1; rw [pow_succ]; ring
    rw [h3]
    generalize ∑ x ∈ Ico 1 (n + 1), C ((1 / 2 : ℚ) ^ x) * Bmod K (n + 1 + 1) x = Y
    ring

/--
---
conclusion: Lax219221.PowersOfTwo.hasAvg_pow
---
An upper chain over $0t$, $t=2^s$, is described by the binary levels: at every level the vertices in the new parity class
form an open-up cup or an open-down cap in an interval of $2^\mu$ consecutive integers. This gives a recursion for the averages, and its solution is the
formula.
-/
theorem hasAvg_pow_proof (K : Kind) {s : ℕ} (hs : 1 ≤ s) :
    HasAvg K (2 ^ s) ((1 + X) * (C ((1 / 2) ^ (s - 1)) +
      ∑ μ ∈ Ico 1 s, C ((1 / 2) ^ μ) * Bmod K s μ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← Epow_eq]
  exact hasAvg_Epow_aux K n

/-- The averages for the powers of two, in recursive form. -/
theorem hasAvg_Epow (K : Kind) (n : ℕ) : HasAvg K (2 ^ (n + 1)) (Epow K n) := by
  have h := Lax219221.PowersOfTwo.hasAvg_pow K (s := n + 1) (by omega)
  rwa [Nat.add_sub_cancel, ← Epow_eq] at h

end Lax219221Proofs
