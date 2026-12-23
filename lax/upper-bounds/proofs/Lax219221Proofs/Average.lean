import Lax219221.Averages
import Lax219221.OneLineHoles
import Lax219221.OpenPairs
import Lax219221.Signatures
import Lax219221Proofs.Mean
import Lax219221Proofs.OddG
import Lax219221Proofs.OddFTail
import Lax219221Proofs.Pow

/-!
# The averages in Propositions 11 to 14
-/

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.OneLineHoles Lax219221.OpenPairs Lax219221.Signatures
open Polynomial Finset

/-- The definition of the average, in other words. -/
theorem hasAvg_iff {K : Kind} {t : ℤ} {E : ℚ[X]} :
    HasAvg K t E ↔ ∀ τ : Signature, Mean₂ (fun x n => P K (τ.line x n) t) E := Iff.rfl

theorem line_half (τ : Signature) (x n c : ℕ) :
    (τ.line (2 * x + c) n).half 0 = (τ.half c).line x n := by
  ext l i
  rw [Signature.half_s, line_s, line_s, Signature.half_s]
  congr 1; push_cast; ring

/-- Even `t`: pass to the restriction to the even numbers. -/
theorem HasAvg.double {K : Kind} {t : ℤ} {E : ℚ[X]} (h : HasAvg K.next t E)
    (hP : ∀ σ : Signature, P K σ (2 * t) = P K.next (σ.half 0) t) : HasAvg K (2 * t) E := by
  refine hasAvg_iff.2 fun τ => ?_
  exact Mean₂.both fun c _ => (hasAvg_iff.1 h (τ.half c)).congr fun x n => by rw [hP, line_half]

end Lax219221Proofs

namespace Lax219221.Averages.HasAvg
export Lax219221Proofs.HasAvg (double)
end Lax219221.Averages.HasAvg

namespace Lax219221Proofs

open Lax219221.Averages Lax219221.OneLineHoles Lax219221.OpenPairs Lax219221.Signatures
open Polynomial Finset

/-- We may assume that `τ_0(x) = -1`. -/
theorem hasAvg_of_low {K : Kind} {t : ℤ} {E : ℚ[X]}
    (h : ∀ (τ : Signature) (c : ℕ), c < 2 → τ.s 0 c = -1 →
      Mean₂ (fun x n => P K (τ.line (2 * x + c) n) t) E) : HasAvg K t E := by
  refine hasAvg_iff.2 fun τ => ?_
  refine Mean₂.both fun c hc => ?_
  rcases τ.sign 0 c with h0 | h0
  · refine (h τ.neg c hc (by simp [h0])).congr fun x n => ?_
    rw [line_neg, P_neg]
  · exact h τ c hc h0

/-- The signature `n ↦ τ_{l+1}(x + t (2 n + 1))`, for `t = 2 m + 1`. -/
def endSig (τ : Signature) (m : ℕ) (x : ℕ) : Signature :=
  (τ.half (x + (2 * m + 1))).restrict 0 0 m

theorem endSig_s (τ : Signature) (m x l : ℕ) (i : ℤ) :
    (endSig τ m x).s l i = τ.s (l + 1) (x + (2 * m + 1) * (2 * i + 1)) := by
  simp only [endSig, Signature.restrict, Signature.half_s, Nat.zero_add]
  congr 1; ring

theorem line_end (τ : Signature) (m x n l : ℕ) :
    (τ.line x n).s (l + 1) (2 * m + 1) = (endSig τ m x).s l n := by
  rw [line_s, endSig_s]

theorem line_zero (τ : Signature) (x n l : ℕ) : (τ.line x n).s l 0 = τ.s l x := by
  rw [line_s]; simp

open Classical in
theorem tail_congr {σ σ' : Signature} {E : ℕ} (h : ∀ l, σ.s l 0 = σ'.s l 0) :
    tail σ E = tail σ' E := by
  have : ∀ e, InK σ e 0 ↔ InK σ' e 0 := fun e =>
    forall₂_congr fun l _ => by rw [h]
  have h2 : ∀ e (Y : ℚ[X]), (if InK σ e 0 then Y else 0) = if InK σ' e 0 then Y else 0 :=
    fun e Y => by by_cases h : InK σ e 0 <;> simp [h, ← this e]
  unfold tail
  exact congrArg₂ _ (congrArg₂ _ rfl (sum_congr rfl fun e _ => h2 e _))
    (sum_congr rfl fun e _ => h2 e _)

/-- `U` for the lower chains, seen from the other end. -/
theorem L_eq_U (K : Kind) (σ : Signature) (t : ℤ) : L K σ t = U K (σ.neg.refl t) t :=
  (U_refl K σ.neg t).symm

/-- Proposition 11. Here `w` is the integer part of `log₂ t`, and
`tailMean w = 1 + (2 - 2^(1-w)) q + (1 - 2^(1-w)) q²`, see `tailMean_eq`. -/
theorem hasAvg_odd_G {K : Kind} (hK : K ≠ .F) {m w : ℕ}
    (hw : ∀ e : ℕ, (2 : ℤ) ^ (e + 1) < 2 * m + 1 ↔ e < w) :
    HasAvg K (2 * m + 1) (tailMean w ^ 2) := by
  refine hasAvg_of_low fun τ c hc h0 => ?_
  refine (Mean₂.tail_mul (fun x => endSig τ m (2 * x + c)) (τ.neg.half c) w).congr fun x n => ?_
  have hx : τ.s 0 ((2 * x + c : ℕ) : ℤ) = -1 := by
    rw [← h0]; exact τ.s0_eq (by push_cast; omega)
  have h1 : (τ.line (2 * x + c) n).s 0 0 = -1 := by rw [line_zero, hx]
  have h2 : (τ.line (2 * x + c) n).s 0 (2 * m + 1) = 1 := by
    rw [Signature.s0_neg _ (i := 0) (by omega), h1]; rfl
  rw [P, U_odd_G K _ hK (by omega) (by omega) h1 hw, L_eq_U,
    U_odd_G K _ hK (by omega) (by omega) (by simp [h2]) hw]
  congr 1
  · refine tail_congr fun l => ?_
    rw [Signature.half_s, mul_zero, add_zero, line_end, shift_s, add_zero]
  · refine tail_congr fun l => ?_
    simp only [Signature.half_s, Signature.refl_s, Signature.neg_s, shift_s, mul_zero, add_zero,
      sub_self, line_zero]
    congr 2; push_cast; ring

end Lax219221Proofs
