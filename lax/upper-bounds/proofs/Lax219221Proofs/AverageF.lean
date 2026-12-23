import Lax219221.Averages
import Lax219221.EvenSpans
import Lax219221.OddSpansMerged
import Lax219221.OneLineHoles
import Lax219221.Position
import Lax219221.Signatures
import Lax219221Proofs.Average
import Mathlib.Tactic.LinearCombination

/-!
# The average for odd `t`, type `F` (Proposition 12), and for `t = 6`
-/

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
open Polynomial Finset

theorem heights_sig {σ : Signature} {t : ℤ} (ht : t % 2 = 1) (h0 : σ.s 0 0 = -1) :
    Heights σ t (-2 + σ.s 1 0) (2 + σ.s 1 t) := by
  have h2 : σ.s 0 t = 1 := by rw [Signature.s0_neg _ (i := 0) (by omega), h0]; rfl
  exact heights_of σ ht h0 (by simp [lead, Lax219221.Signatures.coeff, h0]) (by simp [lead, Lax219221.Signatures.coeff, h2])

/-- The heights for the lower chains, seen from the other end. -/
theorem heights_sig' {σ : Signature} {t : ℤ} (ht : t % 2 = 1) (h0 : σ.s 0 0 = -1) :
    Heights (σ.neg.refl t) t (-2 - σ.s 1 t) (2 - σ.s 1 0) := by
  have h2 : σ.s 0 t = 1 := by rw [Signature.s0_neg _ (i := 0) (by omega), h0]; rfl
  have := heights_sig (σ := σ.neg.refl t) ht (by simp [h2])
  simpa [sub_eq_add_neg] using this

/-- The averages in the four cases `(l, h)` give the average for type `F`. Here `Q₁` belongs to
`(l, h) = (-1, 1)`, `Q₂` to `(-1, 3)` and `(-3, 1)`, `Q₃` to `(-3, 3)`. -/
theorem hasAvg_F_of_cases {m : ℕ} {Q₁ Q₂ Q₃ : ℚ[X]}
    (h1 : ∀ (τ : Signature) (c : ℕ) (d : ℕ → ℕ), τ.s 0 c = -1 → τ.s 1 c = 1 →
      (∀ x, (endSig τ m (4 * x + c)).s 0 (d x) = -1) →
      Mean₂ (fun x n => P .F (τ.line (4 * x + c) (2 * n + d x)) (2 * m + 1)) Q₁)
    (h2 : ∀ σ : Signature, σ.s 0 0 = -1 → σ.s 1 0 = 1 → σ.s 1 (2 * m + 1) = 1 →
      P .F σ (2 * m + 1) = Q₂)
    (h2' : ∀ σ : Signature, σ.s 0 0 = -1 → σ.s 1 0 = -1 → σ.s 1 (2 * m + 1) = -1 →
      P .F σ (2 * m + 1) = Q₂)
    (h3 : ∀ σ : Signature, σ.s 0 0 = -1 → σ.s 1 0 = -1 → σ.s 1 (2 * m + 1) = 1 →
      P .F σ (2 * m + 1) = Q₃) :
    HasAvg .F (2 * m + 1) (C (1 / 4) * Q₁ + C (1 / 2) * Q₂ + C (1 / 4) * Q₃) := by
  refine hasAvg_of_low fun τ c hc h0 => ?_
  -- the parity class of `n` for which `τ₁` is `-1` at the other end
  have hd : ∀ x, ∃ d : ℕ, d < 2 ∧ (endSig τ m x).s 0 d = -1 := by
    intro x
    rcases (endSig τ m x).sign 0 0 with h | h
    · refine ⟨1, by norm_num, ?_⟩
      rw [s_odd _ (by norm_num), h]
    · exact ⟨0, by norm_num, by simpa using h⟩
  choose d hd2 hd using hd
  have hd' : ∀ x, (endSig τ m x).s 0 ((1 - d x : ℕ) : ℤ) = 1 := by
    intro x
    have := hd2 x
    rw [Signature.s0_neg _ (i := d x) (by omega), hd x]; rfl
  have hs : ∀ x n, ∀ e : ℕ, (τ.line x (2 * n + e)).s 1 (2 * m + 1) = (endSig τ m x).s 0 e := by
    intro x n e
    rw [line_end τ m x (2 * n + e) 0]
    exact Signature.s0_eq _ (by push_cast; omega)
  -- the class of `x` modulo `4` for which `τ₁` is `1`
  obtain ⟨b, hb, hb1⟩ : ∃ b : ℕ, b < 2 ∧ τ.s 1 ((c + 2 * b : ℕ) : ℤ) = 1 := by
    rcases τ.sign 1 c with h | h
    · exact ⟨0, by norm_num, by simpa using h⟩
    · refine ⟨1, by norm_num, ?_⟩
      rw [Signature.s1_neg _ (i := c) (by push_cast; omega), h]; rfl
  have hb2 : τ.s 1 ((c + 2 * (1 - b) : ℕ) : ℤ) = -1 := by
    rw [Signature.s1_neg _ (i := (c + 2 * b : ℕ)) (by omega), hb1]
  have e0 : ∀ x n, (τ.line (2 * x + c) n).s 0 0 = -1 := by
    intro x n
    rw [line_zero, ← h0]; exact τ.s0_eq (by push_cast; omega)
  have e1 : ∀ x n, ∀ e : ℕ, (τ.line (2 * (2 * x + e) + c) n).s 1 0 = τ.s 1 (c + 2 * e : ℕ) := by
    intro x n e
    rw [line_zero]; exact τ.s1_eq (by push_cast; omega)
  have m1 : Mean₂ (fun x n => P .F (τ.line (2 * (2 * x + b) + c) n) (2 * m + 1))
      (C (1 / 2) * (Q₁ + Q₂)) := by
    refine Mean₂.split_n (d := fun x => d (2 * (2 * x + b) + c)) (fun x => hd2 _) ?_ ?_
    · have := h1 τ (c + 2 * b) (fun x => d (4 * x + (c + 2 * b)))
        (by rw [← h0]; exact τ.s0_eq (by push_cast; omega)) hb1 (fun x => hd _)
      refine this.congr fun x n => ?_
      rw [show 2 * (2 * x + b) + c = 4 * x + (c + 2 * b) by ring]
    · refine (Mean₂.const Q₂).congr fun x n => ?_
      exact h2 _ (e0 _ _) (by rw [e1, hb1]) (by rw [hs, hd'])
  have m2 : Mean₂ (fun x n => P .F (τ.line (2 * (2 * x + (1 - b)) + c) n) (2 * m + 1))
      (C (1 / 2) * (Q₂ + Q₃)) := by
    refine Mean₂.split_n (d := fun x => d (2 * (2 * x + (1 - b)) + c)) (fun x => hd2 _) ?_ ?_
    · refine (Mean₂.const Q₂).congr fun x n => ?_
      exact h2' _ (e0 _ _) (by rw [e1, hb2]) (by rw [hs, hd])
    · refine (Mean₂.const Q₃).congr fun x n => ?_
      exact h3 _ (e0 _ _) (by rw [e1, hb2]) (by rw [hs, hd'])
  have := Mean₂.split_x (f := fun x n => P .F (τ.line (2 * x + c) n) (2 * m + 1)) hb m1 m2
  have e : C (1 / 2) * (C (1 / 2) * (Q₁ + Q₂) + C (1 / 2) * (Q₂ + Q₃)) =
      C (1 / 4) * Q₁ + C (1 / 2) * Q₂ + C (1 / 4) * Q₃ := by
    have h4 : (C (1 / 4) : ℚ[X]) = C (1 / 2) * C (1 / 2) := by rw [← C_mul]; norm_num
    have h5 : (C (1 / 2) : ℚ[X]) = C (1 / 2) * C (1 / 2) + C (1 / 2) * C (1 / 2) := by
      rw [← C_mul, ← C_add]; norm_num
    rw [h4]
    linear_combination (-Q₂) * h5
  rwa [e] at this

/-- `η(t)` in Proposition 12, divided by two. -/
def eta (t : ℤ) : ℕ := if t % 12 = 1 ∨ t % 12 = 11 then 2 else 1

theorem U_m3_3 {τ : Signature} {t : ℤ} (ht : t % 2 = 1) (h7 : 7 ≤ t) (H : Heights τ t (-3) 3) :
    U .F τ t = (1 + X) ^ eta t := by
  obtain ⟨s, hs⟩ : ∃ s, s = t / 12 := ⟨_, rfl⟩
  have hr : t % 12 = 1 ∨ t % 12 = 3 ∨ t % 12 = 5 ∨ t % 12 = 7 ∨ t % 12 = 9 ∨ t % 12 = 11 := by omega
  rcases hr with r | r | r | r | r | r
  · rw [eta, if_pos (by omega)]
    exact U_m3_3_two ht H (a := 4 * s - 2) (b := 8 * s - 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [eta, if_neg (by omega), pow_one]
    exact U_m3_3_b ht H (a := 4 * s - 2) (b := 8 * s + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [eta, if_neg (by omega), pow_one]
    exact U_m3_3_b ht H (a := 4 * s - 2) (b := 8 * s + 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [eta, if_neg (by omega), pow_one]
    exact U_m3_3_a ht H (a := 4 * s + 2) (b := 8 * s + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [eta, if_neg (by omega), pow_one]
    exact U_m3_3_a ht H (a := 4 * s + 2) (b := 8 * s + 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [eta, if_pos (by omega)]
    exact U_m3_3_two ht H (a := 4 * s + 2) (b := 8 * s + 5) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The cases `(-1, 3)` and `(-3, 1)` together. -/
theorem U_mixed {τ τ' : Signature} {t : ℤ} (ht : t % 2 = 1) (h7 : 7 ≤ t)
    (H : Heights τ t (-1) 3) (H' : Heights τ' t (-3) 1) :
    U .F τ t * U .F τ' t = (1 + X) ^ 3 := by
  obtain ⟨s, hs⟩ : ∃ s, s = t / 8 := ⟨_, rfl⟩
  have hr : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
  rcases hr with r | r | r | r
  · rw [U_m1_3_one ht H (b := 4 * s - 1) (by omega) (by omega) (by omega) (by omega),
      U_m3_1_two ht h7 H' (a := 4 * s - 2) (by omega) (by omega) (by omega) (by omega)]
    ring
  · rw [U_m1_3_one ht H (b := 4 * s + 1) (by omega) (by omega) (by omega) (by omega),
      U_m3_1_two ht h7 H' (a := 4 * s - 2) (by omega) (by omega) (by omega) (by omega)]
    ring
  · rw [U_m1_3_two ht H (b := 4 * s - 1) (by omega) (by omega) (by omega) (by omega),
      U_m3_1_one ht (by omega) H' (a := 4 * s + 2) (by omega) (by omega) (by omega) (by omega)]
    ring
  · rw [U_m1_3_two ht H (b := 4 * s + 1) (by omega) (by omega) (by omega) (by omega),
      U_m3_1_one ht (by omega) H' (a := 4 * s + 2) (by omega) (by omega) (by omega) (by omega)]
    ring

/-- Proposition 12, `t ≥ 7`. Here `w + 1` is the integer part of `log₂ t`. -/
theorem hasAvg_odd_F {m w : ℕ} (h7 : 3 ≤ m)
    (hw : ∀ e : ℕ, (2 : ℤ) ^ (e + 2) < 2 * m + 1 ↔ e < w) :
    HasAvg .F (2 * m + 1) (C (1 / 4) * tailMean w ^ 2 + C (1 / 2) * (1 + X) ^ 3 +
      C (1 / 4) * (1 + X) ^ (2 * eta (2 * m + 1))) := by
  have ht : (2 * (m : ℤ) + 1) % 2 = 1 := by omega
  refine hasAvg_F_of_cases ?_ ?_ ?_ ?_
  · intro τ c d h0 h1 hd
    refine (Mean₂.tail_mul (fun x => (endSig τ m (4 * x + c)).half (d x))
      ((τ.neg.half c).half 0) w).congr fun x n => ?_
    set σ := τ.line (4 * x + c) (2 * n + d x) with hσ
    have s0 : σ.s 0 0 = -1 := by
      rw [hσ, line_zero, ← h0]; exact τ.s0_eq (by push_cast; omega)
    have s1 : σ.s 1 0 = 1 := by
      rw [hσ, line_zero, ← h1]; exact τ.s1_eq (by push_cast; omega)
    have s2 : σ.s 1 (2 * m + 1) = -1 := by
      rw [hσ, line_end τ m _ _ 0, ← hd x]
      exact Signature.s0_eq _ (by push_cast; omega)
    have H := heights_sig ht s0
    have H' := heights_sig' ht s0
    rw [s1, s2] at H H'
    norm_num at H H'
    rw [P, L_eq_U, U_m1_1 ht (by omega) H hw, U_m1_1 ht (by omega) H' hw]
    congr 1
    · refine tail_congr fun l => ?_
      simp only [Signature.half_s, shift_s, mul_zero, add_zero]
      rw [hσ, line_end τ m _ _ (l + 1)]
      congr 1; push_cast; ring
    · refine tail_congr fun l => ?_
      simp only [Signature.half_s, Signature.refl_s, Signature.neg_s, shift_s, mul_zero, add_zero,
        sub_self]
      rw [hσ, line_zero]
      congr 2; push_cast; ring
  · intro σ s0 s1 s2
    have H := heights_sig ht s0
    have H' := heights_sig' ht s0
    rw [s1, s2] at H H'
    norm_num at H H'
    rw [P, L_eq_U, U_mixed ht (by omega) H H']
  · intro σ s0 s1 s2
    have H := heights_sig ht s0
    have H' := heights_sig' ht s0
    rw [s1, s2] at H H'
    norm_num at H H'
    rw [P, L_eq_U, mul_comm, U_mixed ht (by omega) H' H]
  · intro σ s0 s1 s2
    have H := heights_sig ht s0
    have H' := heights_sig' ht s0
    rw [s1, s2] at H H'
    norm_num at H H'
    rw [P, L_eq_U, U_m3_3 ht (by omega) H, U_m3_3 ht (by omega) H', ← pow_add]
    congr 1; ring

/--
---
conclusion: Lax219221.OddSpansMerged.hasAvg_three
---
For every signature with $\tau_0(0)=-1$ the numbers $1$ and $2$ are considered directly. This gives $U_3L_3=(1+q)^2$ in all cases.
-/
theorem hasAvg_three_proof : HasAvg .F 3 ((1 + X) ^ 2) := by
  have key : ∀ σ : Signature, σ.s 0 0 = -1 → P .F σ 3 = (1 + X) ^ 2 := by
    intro σ s0
    have a := σ.sign 1 0
    have b := σ.sign 1 3
    rw [P, L_eq_U, U_three (by omega) (by omega) (heights_sig (by norm_num) s0),
      U_three (by omega) (by omega) (heights_sig' (by norm_num) s0), sq]
  refine hasAvg_of_low fun τ c hc h0 => (Mean₂.const _).congr fun x n => key _ ?_
  rw [line_zero, ← h0]; exact τ.s0_eq (by push_cast; omega)

/--
---
conclusion: Lax219221.OddSpansMerged.hasAvg_five
---
The four combinations of the signs $\tau_1(0)$ and $\tau_1(5)$ are considered separately. In each case the chains are listed.
-/
theorem hasAvg_five_proof : HasAvg .F 5 (C (3 / 4) * (1 + X) ^ 2 + C (1 / 4) * (1 + X) ^ 4) := by
  have key := hasAvg_F_of_cases (m := 2) (Q₁ := (1 + X) ^ 4) (Q₂ := (1 + X) ^ 2)
    (Q₃ := (1 + X) ^ 2) ?_ ?_ ?_ ?_
  · norm_num at key
    have e : (C (1 / 4) * (1 + X) ^ 4 + C (1 / 2) * (1 + X) ^ 2 + C (1 / 4) * (1 + X) ^ 2 : ℚ[X]) =
        C (3 / 4) * (1 + X) ^ 2 + C (1 / 4) * (1 + X) ^ 4 := by
      have : (C (3 / 4) : ℚ[X]) = C (1 / 2) + C (1 / 4) := by rw [← C_add]; norm_num
      rw [this]; ring
    rwa [e] at key
  · intro τ c d h0 h1 hd
    refine (Mean₂.const _).congr fun x n => ?_
    set σ := τ.line (4 * x + c) (2 * n + d x) with hσ
    have s0 : σ.s 0 0 = -1 := by
      rw [hσ, line_zero, ← h0]; exact τ.s0_eq (by push_cast; omega)
    have s1 : σ.s 1 0 = 1 := by
      rw [hσ, line_zero, ← h1]; exact τ.s1_eq (by push_cast; omega)
    have s2 : σ.s 1 (2 * (2 : ℕ) + 1) = -1 := by
      rw [hσ, line_end τ 2 _ _ 0, ← hd x]
      exact Signature.s0_eq _ (by push_cast; omega)
    norm_num at s2 ⊢
    have H := heights_sig (t := 5) (by norm_num) s0
    have H' := heights_sig' (t := 5) (by norm_num) s0
    rw [s1, s2] at H H'
    norm_num at H H'
    rw [P, L_eq_U, U_five_m1_1 H, U_five_m1_1 H']; ring
  all_goals
    intro σ s0 s1 s2
    norm_num at s2 ⊢
    have H := heights_sig (t := 5) (by norm_num) s0
    have H' := heights_sig' (t := 5) (by norm_num) s0
    rw [s1, s2] at H H'
    norm_num at H H'
  · rw [P, L_eq_U, U_five_m1_3 H, U_m3_1_one (a := 2) (by norm_num) (by norm_num) H' (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), sq]
  · rw [P, L_eq_U, U_five_m1_3 H', U_m3_1_one (a := 2) (by norm_num) (by norm_num) H (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), sq]
  · rw [P, L_eq_U, U_m3_3_b (a := -2) (b := 3) (by norm_num) H (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), U_m3_3_b (a := -2) (b := 3) (by norm_num) H' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), sq]

/-- Proposition 13, `t = 6`: here one odd number may be an interior vertex. -/
theorem U_six {σ : Signature} (h0 : σ.s 0 0 = -1) :
    U .F σ 6 = if σ.s 1 1 = -1 then (1 + X) ^ 2 else 1 + X := by
  have s1 : σ.s 0 1 = 1 := by rw [s_odd _ (by norm_num), h0]; rfl
  have g3 := leadF_two σ (i := 1) (j := 3) (by norm_num)
  have g5 := lead_four .F σ (i := 1) (j := 5) (by norm_num)
  have g2 := leadF_two σ (i := 0) (j := 2) (by norm_num)
  have g4 := lead_four .F σ (i := 0) (j := 4) (by norm_num)
  have g6 := leadF_two σ (i := 0) (j := 6) (by norm_num)
  have c2 : ∀ a b : ℤ, a ≠ b → ({a, b} : Finset ℤ).card = 2 := fun a b h => card_pair h
  have mem1 : ∀ {a b p : ℤ}, p ∈ insert 0 (insert 6 ({a, b} : Finset ℤ)) →
      p = 0 ∨ p = 6 ∨ p = a ∨ p = b := fun h => by simpa using h
  have mem2 : ∀ {a p : ℤ}, p ∈ insert 0 (insert 6 ({a} : Finset ℤ)) →
      p = 0 ∨ p = 6 ∨ p = a := fun h => by simpa using h
  rw [s1] at g3
  rw [h0] at g2 g6
  have g1 : lead .F σ 1 = 2 + σ.s 1 1 := by simp [lead, Lax219221.Signatures.coeff, s1]
  have g0 : lead .F σ 0 = -2 + σ.s 1 0 := by simp [lead, Lax219221.Signatures.coeff, h0]
  rcases σ.sign 1 1 with a | a <;> rcases σ.sign 1 0 with b | b <;> rw [a] at g1 <;>
    rw [b] at g0 <;> rw [g1] at g3 g5 <;> rw [g0] at g2 g4 g6 <;> norm_num at g0 g1 g2 g3 g4 g5 g6
  · -- heights -1, 3, -3, 1, -1, 3, -3
    rw [if_neg (by omega), ← pow_one (1 + X), ← card_singleton (4 : ℤ)]
    refine U_eq_pow .F σ (upperChain_of_lead ?_ ?_) ?_
    · intro k hk; obtain rfl := mem_singleton.1 hk
      simp only [D, g0, g4, g6]; omega
    · intro k k1 k2 k3 p hp q hq k4 k5
      obtain rfl | rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      all_goals
        simp only [D, g0, g1, g2, g3, g4, g5, g6] at k3
        rcases mem2 hp with rfl | rfl | rfl <;> rcases mem2 hq with rfl | rfl | rfl <;>
          simp only [D, g0, g1, g2, g3, g4, g5, g6] <;> omega
    · intro z hz
      obtain ⟨z1, z2, z3, z4⟩ := hz.block
      have := z4 4 (by omega) (by omega) (by simp only [D, g0, g4, g6]; omega)
      rw [mem_singleton]
      obtain rfl | rfl | rfl | rfl | rfl : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
      all_goals simp only [D, g0, g1, g2, g3, g4, g5, g6] at z3 this; omega
  · -- heights -3, 3, -1, 1, -3, 3, -1
    rw [if_neg (by omega), ← pow_one (1 + X), ← card_singleton (2 : ℤ)]
    refine U_eq_pow .F σ (upperChain_of_lead ?_ ?_) ?_
    · intro k hk; obtain rfl := mem_singleton.1 hk
      simp only [D, g0, g2, g6]; omega
    · intro k k1 k2 k3 p hp q hq k4 k5
      obtain rfl | rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      all_goals
        simp only [D, g0, g1, g2, g3, g4, g5, g6] at k3
        rcases mem2 hp with rfl | rfl | rfl <;> rcases mem2 hq with rfl | rfl | rfl <;>
          simp only [D, g0, g1, g2, g3, g4, g5, g6] <;> omega
    · intro z hz
      obtain ⟨z1, z2, z3, z4⟩ := hz.block
      have := z4 2 (by omega) (by omega) (by simp only [D, g0, g2, g6]; omega)
      rw [mem_singleton]
      obtain rfl | rfl | rfl | rfl | rfl : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
      all_goals simp only [D, g0, g1, g2, g3, g4, g5, g6] at z3 this; omega
  · -- heights -1, 1, -3, 3, -1, 1, -3
    rw [if_pos a, ← c2 1 4 (by norm_num)]
    refine U_eq_pow .F σ (upperChain_of_lead ?_ ?_) ?_
    · intro k hk
      rw [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp only [D, g0, g1, g4, g6] <;> omega
    · intro k k1 k2 k3 p hp q hq k4 k5
      obtain rfl | rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      all_goals
        simp only [D, g0, g1, g2, g3, g4, g5, g6] at k3
        rcases mem1 hp with rfl | rfl | rfl | rfl <;>
        rcases mem1 hq with rfl | rfl | rfl | rfl <;>
          simp only [D, g0, g1, g2, g3, g4, g5, g6] <;> omega
    · intro z hz
      obtain ⟨z1, z2, z3, z4⟩ := hz.block
      have := z4 4 (by omega) (by omega) (by simp only [D, g0, g4, g6]; omega)
      rw [mem_insert, mem_singleton]
      obtain rfl | rfl | rfl | rfl | rfl : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
      all_goals simp only [D, g0, g1, g2, g3, g4, g5, g6] at z3 this; omega
  · -- heights -3, 1, -1, 3, -3, 1, -1
    rw [if_pos a, ← c2 2 5 (by norm_num)]
    refine U_eq_pow .F σ (upperChain_of_lead ?_ ?_) ?_
    · intro k hk
      rw [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp only [D, g0, g2, g5, g6] <;> omega
    · intro k k1 k2 k3 p hp q hq k4 k5
      obtain rfl | rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      all_goals
        simp only [D, g0, g1, g2, g3, g4, g5, g6] at k3
        rcases mem1 hp with rfl | rfl | rfl | rfl <;>
        rcases mem1 hq with rfl | rfl | rfl | rfl <;>
          simp only [D, g0, g1, g2, g3, g4, g5, g6] <;> omega
    · intro z hz
      obtain ⟨z1, z2, z3, z4⟩ := hz.block
      have := z4 2 (by omega) (by omega) (by simp only [D, g0, g2, g6]; omega)
      rw [mem_insert, mem_singleton]
      obtain rfl | rfl | rfl | rfl | rfl : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
      all_goals simp only [D, g0, g1, g2, g3, g4, g5, g6] at z3 this; omega

theorem L_six {σ : Signature} (h0 : σ.s 0 0 = -1) : L .F σ 6 = 1 + X := by
  have h3 : ((σ.half 0).neg.s 0 3) = -(σ.half 0).neg.s 0 0 := s_odd _ (by norm_num)
  rw [show (6 : ℤ) = 2 * 3 by norm_num, L_half .F σ h0]
  have key : ∀ ρ : Signature, ρ.s 0 0 = -1 → U .G ρ 3 = 1 + X := by
    intro ρ h
    rw [U_odd_G .G ρ (by simp) (by norm_num) (by norm_num) h (E := 1)]
    · simp [tail, inK_zero]
    · intro e
      cases e with
      | zero => norm_num
      | succ e =>
        have : (0 : ℤ) < 2 ^ e := by positivity
        rw [show (2 : ℤ) ^ (e + 1 + 1) = 4 * 2 ^ e by ring]
        omega
  change U .G (σ.half 0).neg 3 = 1 + X
  rcases (σ.half 0).neg.sign 0 0 with h | h
  · rw [← U_refl]
    refine key _ ?_
    rw [Signature.refl_s, sub_zero, h3, h]
  · exact key _ h

/--
---
conclusion: Lax219221.EvenSpans.hasAvg_six
---
If $\tau_0(0)=-1$, then one of the odd numbers can be an interior vertex of an upper chain, and $U_6$ is $(1+q)^2$ or $1+q$,
according to the sign $\tau_1(1)$. Moreover, $L_6=1+q$. Both signs occur equally often.
-/
theorem hasAvg_six_proof : HasAvg .F 6 ((1 + X) ^ 2 * (1 + C (1 / 2) * X)) := by
  refine hasAvg_of_low fun τ c hc h0 => ?_
  have e0 : ∀ x n, (τ.line (2 * x + c) n).s 0 0 = -1 := by
    intro x n
    rw [line_zero, ← h0]; exact τ.s0_eq (by push_cast; omega)
  have hd : ∀ x, ∃ d : ℕ, d < 2 ∧ (endSig τ 0 x).s 0 d = -1 := by
    intro x
    rcases (endSig τ 0 x).sign 0 0 with h | h
    · refine ⟨1, by norm_num, ?_⟩
      rw [s_odd _ (by norm_num), h]
    · exact ⟨0, by norm_num, by simpa using h⟩
  choose d hd2 hd using hd
  have hs : ∀ x n, ∀ e : ℕ, (τ.line x (2 * n + e)).s 1 1 = (endSig τ 0 x).s 0 e := by
    intro x n e
    have := line_end τ 0 x (2 * n + e) 0
    norm_num at this
    rw [this]
    exact Signature.s0_eq _ (by push_cast; omega)
  have hd' : ∀ x, (endSig τ 0 x).s 0 ((1 - d x : ℕ) : ℤ) = 1 := by
    intro x
    have := hd2 x
    rw [Signature.s0_neg _ (i := d x) (by omega), hd x]; rfl
  have m1 : Mean₂ (fun x n => P .F (τ.line (2 * x + c) (2 * n + d (2 * x + c))) 6)
      ((1 + X) ^ 2 * (1 + X)) :=
    (Mean₂.const _).congr fun x n => by
      rw [P, U_six (e0 _ _), L_six (e0 _ _), if_pos (by rw [hs, hd])]
  have m2 : Mean₂ (fun x n => P .F (τ.line (2 * x + c) (2 * n + (1 - d (2 * x + c)))) 6)
      ((1 + X) * (1 + X)) :=
    (Mean₂.const _).congr fun x n => by
      rw [P, U_six (e0 _ _), L_six (e0 _ _), if_neg (by rw [hs, hd']; norm_num)]
  have := Mean₂.split_n (f := fun x n => P .F (τ.line (2 * x + c) n) 6) (fun x => hd2 _) m1 m2
  have e : (C (1 / 2) * ((1 + X) ^ 2 * (1 + X) + (1 + X) * (1 + X)) : ℚ[X]) =
      (1 + X) ^ 2 * (1 + C (1 / 2) * X) := by
    have h5 : (1 : ℚ[X]) = C (1 / 2) + C (1 / 2) := by rw [← C_add]; norm_num
    linear_combination (-(1 + X) ^ 2) * h5
  rwa [e] at this

end Lax219221Proofs
