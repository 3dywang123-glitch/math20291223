import Lax219221.Position
import Lax219221.Signatures
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Parity

/-!
# Signatures and the functions `F`, `F'`, `H`

The three functions are power series in `δ`, and only the orientations of triples for all
sufficiently small `δ > 0` matter. "Above" is defined by the sign of the first non-zero coefficient
of the determinant. That this is the same as "above" for the real functions with small `δ` is proved
in the module `Real`.
-/

namespace Lax219221Proofs

open Lax219221.Position Lax219221.Signatures

namespace Signature

variable (τ : Signature)

/-- The restriction `τ^{c,2}` to a parity class. -/
def half (c : ℤ) : Signature where
  s l i := τ.s (l + 1) (c + 2 * i)
  sign l i := τ.sign _ _
  anti l i := by
    have h : c + 2 * (i + 2 ^ l) = c + 2 * i + 2 ^ (l + 1) := by rw [pow_succ]; ring
    rw [h, τ.anti]

/-- The reflected signature `i ↦ τ_l(t - i)`. -/
def refl (t : ℤ) : Signature where
  s l i := τ.s l (t - i)
  sign l i := τ.sign _ _
  anti l i := by
    have h : t - i = t - (i + 2 ^ l) + 2 ^ l := by ring
    rw [h, τ.anti, neg_neg]

@[simp] theorem half_s (c : ℤ) (l : ℕ) (i : ℤ) : (half τ c).s l i = τ.s (l + 1) (c + 2 * i) := rfl

@[simp] theorem neg_s (l : ℕ) (i : ℤ) : τ.neg.s l i = -τ.s l i := rfl

@[simp] theorem refl_s (t : ℤ) (l : ℕ) (i : ℤ) : (refl τ t).s l i = τ.s l (t - i) := rfl

@[ext] theorem ext' {σ τ : Signature} (h : ∀ l i, σ.s l i = τ.s l i) : σ = τ := by
  cases σ; cases τ; congr; funext l i; exact h l i

@[simp] theorem neg_neg' : τ.neg.neg = τ := by ext l i; simp

theorem half_neg (c : ℤ) : half τ.neg c = (half τ c).neg := rfl

theorem s_eq {l : ℕ} {i j : ℤ} (h : (j - i) % 2 ^ (l + 1) = 0) : τ.s l j = τ.s l i := by
  obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h
  have : j = i + 2 ^ (l + 1) * n := by linarith
  rw [this, τ.even_mul]

theorem s_neg {l : ℕ} {i j : ℤ} (h : (j - i) % 2 ^ (l + 1) = 2 ^ l) : τ.s l j = -τ.s l i := by
  have h1 := Int.emod_add_mul_ediv (j - i) (2 ^ (l + 1))
  rw [h] at h1
  have : j = i + 2 ^ l * (2 * ((j - i) / 2 ^ (l + 1)) + 1) := by
    rw [pow_succ] at h1 ⊢; linarith
  rw [this, τ.odd_mul]

theorem s0_eq {i j : ℤ} (h : (j - i) % 2 = 0) : τ.s 0 j = τ.s 0 i := s_eq τ (by simpa using h)

theorem s0_neg {i j : ℤ} (h : (j - i) % 2 = 1) : τ.s 0 j = -τ.s 0 i := s_neg τ (by simpa using h)

theorem s1_eq {i j : ℤ} (h : (j - i) % 4 = 0) : τ.s 1 j = τ.s 1 i := s_eq τ (by simpa using h)

theorem s1_neg {i j : ℤ} (h : (j - i) % 4 = 2) : τ.s 1 j = -τ.s 1 i := s_neg τ (by simpa using h)

end Signature

end Lax219221Proofs

namespace Lax219221.Signatures.Signature
export Lax219221Proofs.Signature (half refl half_s neg_s refl_s ext' neg_neg' half_neg s_eq s_neg s0_eq s0_neg s1_eq s1_neg)
end Lax219221.Signatures.Signature

namespace Lax219221Proofs

open Lax219221.Position Lax219221.Signatures

theorem LexPos.asymm {d : ℕ → ℤ} (h : LexPos d) (h' : LexPos fun n => -d n) : False := by
  obtain ⟨n, h1, h2⟩ := h
  obtain ⟨m, h3, h4⟩ := h'
  rcases lt_trichotomy n m with h | h | h
  · have := h3 n h; simp only at this; omega
  · subst h; simp only at h4; omega
  · have := h1 m h; simp only at h4; omega

end Lax219221Proofs

namespace Lax219221.Position.LexPos
export Lax219221Proofs.LexPos (asymm)
end Lax219221.Position.LexPos

namespace Lax219221Proofs

open Lax219221.Position Lax219221.Signatures

theorem lexPos_lead {d : ℕ → ℤ} (h : d 0 ≠ 0) : LexPos d ↔ 0 < d 0 := by
  constructor
  · rintro ⟨n, h1, h2⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h2
    · exact absurd (h1 0 hn) h
  · exact fun h => ⟨0, by simp, h⟩

theorem lexPos_shift {d e : ℕ → ℤ} (h : d 0 = 0) (h' : ∀ n, d (n + 1) = 2 * e n) :
    LexPos d ↔ LexPos e := by
  constructor
  · rintro ⟨n, h1, h2⟩
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨n, fun m hm => ?_, ?_⟩
      · have := h1 (m + 1) (by omega); rw [h'] at this; omega
      · rw [h'] at h2; omega
  · rintro ⟨n, h1, h2⟩
    refine ⟨n + 1, fun m hm => ?_, by rw [h']; omega⟩
    cases m with
    | zero => exact h
    | succ m => rw [h', h1 m (by omega)]; rfl

theorem lexPos_congr {d e : ℕ → ℤ} (h' : ∀ n, d n = 2 * e n) : LexPos d ↔ LexPos e := by
  constructor
  · rintro ⟨n, h1, h2⟩
    refine ⟨n, fun m hm => ?_, ?_⟩
    · have := h1 m hm; rw [h'] at this; omega
    · rw [h'] at h2; omega
  · rintro ⟨n, h1, h2⟩
    refine ⟨n, fun m hm => ?_, by rw [h']; omega⟩
    rw [h', h1 m hm]; rfl

variable (K : Kind) (τ : Signature)

theorem coeff_neg (n : ℕ) (i : ℤ) : coeff τ.neg K n i = -coeff τ K n i := by
  cases K <;> cases n <;> simp [coeff] <;> ring

theorem above_neg {i k j : ℤ} : Above K τ.neg i k j ↔ Below K τ i k j := by
  unfold Above Below
  apply iff_of_eq; congr 1; funext n
  simp only [D, coeff_neg]; ring

theorem below_neg {i k j : ℤ} : Below K τ.neg i k j ↔ Above K τ i k j := by
  rw [← above_neg, Signature.neg_neg']

theorem coeff_refl (t : ℤ) (n : ℕ) (i : ℤ) : coeff (τ.refl t) K n i = coeff τ K n (t - i) := by
  cases K <;> cases n <;> simp [coeff]

theorem above_refl {t i k j : ℤ} :
    Above K (τ.refl t) i k j ↔ Above K τ (t - j) (t - k) (t - i) := by
  unfold Above
  apply iff_of_eq; congr 1; funext n
  simp only [D, coeff_refl]; ring

/-- (11) in the paper: restriction to a parity class. -/
theorem above_half (c i k j : ℤ) :
    Above K τ (c + 2 * i) (c + 2 * k) (c + 2 * j) ↔ Above K.next (τ.half c) i k j := by
  have e0 : ∀ i, τ.s 0 (c + 2 * i) = τ.s 0 c := fun i => τ.s0_eq (by omega)
  cases K with
  | F =>
    refine lexPos_congr fun n => ?_
    cases n with
    | zero => simp only [D, coeff, Kind.next, Signature.half_s, Nat.mul_zero, Nat.zero_add, e0]; ring
    | succ n =>
      simp only [D, coeff, Kind.next, Signature.half_s, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; ring
  | G =>
    refine lexPos_shift ?_ fun n => ?_
    · simp only [D, coeff, e0]; ring
    · simp only [D, coeff, Kind.next, Signature.half_s, show 2 * n + 2 = 2 * n + 1 + 1 by ring]; ring
  | H =>
    refine lexPos_shift ?_ fun n => ?_
    · simp only [D, coeff, e0]; ring
    · simp only [D, coeff, Kind.next, Signature.half_s]; ring

theorem below_half (c i k j : ℤ) :
    Below K τ (c + 2 * i) (c + 2 * k) (c + 2 * j) ↔ Below K.next (τ.half c) i k j := by
  rw [← above_neg, above_half, Signature.half_neg, above_neg]

/-- Lemma 3, first part: the leading terms decide unless the three numbers have the same parity. -/
theorem lead_ne_zero_of_parity {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬((k - i) % 2 = 0 ∧ (j - k) % 2 = 0)) : D (coeff τ K 0) i k j ≠ 0 := by
  have key : ∀ a b c : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      ((k - i) % 2 = 0 → b = a) → ((k - i) % 2 = 1 → b = -a) →
      ((j - k) % 2 = 0 → c = b) → ((j - k) % 2 = 1 → c = -b) →
      b * (j - i) - a * (j - k) - c * (k - i) ≠ 0 := by
    intro a b c ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega
  have a1 := τ.sign 0 i
  have a2 := τ.sign 0 k
  have a3 := τ.sign 0 j
  have b1 : (k - i) % 2 = 0 → τ.s 0 k = τ.s 0 i := τ.s0_eq
  have b2 : (k - i) % 2 = 1 → τ.s 0 k = -τ.s 0 i := τ.s0_neg
  have b3 : (j - k) % 2 = 0 → τ.s 0 j = τ.s 0 k := τ.s0_eq
  have b4 : (j - k) % 2 = 1 → τ.s 0 j = -τ.s 0 k := τ.s0_neg
  cases K with
  | G => exact key _ _ _ a1 a2 a3 b1 b2 b3 b4
  | H => exact key _ _ _ a1 a2 a3 b1 b2 b3 b4
  | F =>
    have c1 := τ.sign 1 i
    have c2 := τ.sign 1 k
    have c3 := τ.sign 1 j
    have d1 : (k - i) % 4 = 2 → τ.s 1 k = -τ.s 1 i := τ.s1_neg
    have d0 : (k - i) % 4 = 0 → τ.s 1 k = τ.s 1 i := τ.s1_eq
    have d2 : (j - k) % 4 = 0 → τ.s 1 j = τ.s 1 k := τ.s1_eq
    have d3 : (j - k) % 4 = 2 → τ.s 1 j = -τ.s 1 k := τ.s1_neg
    have d4 : (j - i) % 4 = 0 → τ.s 1 j = τ.s 1 i := τ.s1_eq
    have d5 : (j - i) % 4 = 2 → τ.s 1 j = -τ.s 1 i := τ.s1_neg
    simp only [D, coeff, Nat.mul_zero, Nat.zero_add]
    generalize τ.s 0 i = x1 at *; generalize τ.s 0 k = x2 at *; generalize τ.s 0 j = x3 at *
    generalize τ.s 1 i = y1 at *; generalize τ.s 1 k = y2 at *; generalize τ.s 1 j = y3 at *
    clear key
    rcases Int.emod_two_eq_zero_or_one (k - i) with p | p <;>
    rcases Int.emod_two_eq_zero_or_one (j - k) with q | q
    · exact absurd ⟨p, q⟩ h
    · obtain rfl := b1 p
      obtain rfl := b4 q
      clear b1 b2 b3 b4 h a2 a3 d2 d3 d4 d5
      rcases (by omega : (k - i) % 4 = 0 ∨ (k - i) % 4 = 2) with r | r
      · obtain rfl := d0 r
        clear d0 d1 c2
        rcases a1 with rfl | rfl <;> rcases c1 with rfl | rfl <;> rcases c3 with rfl | rfl <;> omega
      · obtain rfl := d1 r
        clear d0 d1 c2
        rcases a1 with rfl | rfl <;> rcases c1 with rfl | rfl <;> rcases c3 with rfl | rfl <;> omega
    · obtain rfl := b2 p
      obtain rfl := b3 q
      clear b1 b2 b3 b4 h a2 a3 d0 d1 d4 d5
      rcases (by omega : (j - k) % 4 = 0 ∨ (j - k) % 4 = 2) with r | r
      · obtain rfl := d2 r
        clear d2 d3 c3
        rcases a1 with rfl | rfl <;> rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> omega
      · obtain rfl := d3 r
        clear d2 d3 c3
        rcases a1 with rfl | rfl <;> rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> omega
    · obtain rfl := b2 p
      obtain rfl := b4 q
      clear b1 b2 b3 b4 h a2 a3 d0 d1 d2 d3
      rcases (by omega : (j - i) % 4 = 0 ∨ (j - i) % 4 = 2) with r | r
      · obtain rfl := d4 r
        clear d4 d5 c3
        rcases a1 with rfl | rfl <;> rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> omega
      · obtain rfl := d5 r
        clear d4 d5 c3
        rcases a1 with rfl | rfl <;> rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> omega

theorem above_lead_of_parity {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬((k - i) % 2 = 0 ∧ (j - k) % 2 = 0)) :
    Above K τ i k j ↔ 0 < D (coeff τ K 0) i k j :=
  lexPos_lead (lead_ne_zero_of_parity K τ h1 h2 h)

theorem below_lead_of_parity {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬((k - i) % 2 = 0 ∧ (j - k) % 2 = 0)) :
    Below K τ i k j ↔ D (coeff τ K 0) i k j < 0 := by
  have := lead_ne_zero_of_parity K τ h1 h2 h
  exact (lexPos_lead (d := fun n => -D (coeff τ K n) i k j) (by simpa using this)).trans (by simp)

/--
---
conclusion: Lax219221.Position.above_or_below
---
If $i,k,j$ do not have the same parity, then the leading terms decide. Otherwise the statement is
reduced to the restriction of the function to the parity class of $i$ and to the numbers $0$, $(k-i)/2$, $(j-i)/2$, by induction on $j-i$.
-/
theorem above_or_below_proof {i k j : ℤ} (h1 : i < k) (h2 : k < j) :
    Above K τ i k j ∨ Below K τ i k j := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j - i).toNat = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing K τ i k j with
  | _ n ih =>
    by_cases h : (k - i) % 2 = 0 ∧ (j - k) % 2 = 0
    · obtain ⟨k', rfl⟩ : ∃ k', k = i + 2 * k' := ⟨(k - i) / 2, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = i + 2 * j' := ⟨(j - i) / 2, by omega⟩
      have := ih (j' - 0).toNat (by omega) K.next (τ.half i) (i := 0) (k := k') (j := j')
        (by omega) (by omega) rfl
      have e : i = i + 2 * 0 := by ring
      rw [← above_half, ← below_half, ← e] at this
      exact this
    · rw [above_lead_of_parity K τ h1 h2 h, below_lead_of_parity K τ h1 h2 h]
      have := lead_ne_zero_of_parity K τ h1 h2 h
      omega

theorem not_above {i k j : ℤ} (h1 : i < k) (h2 : k < j) :
    ¬Above K τ i k j ↔ Below K τ i k j :=
  ⟨fun h => (above_or_below K τ h1 h2).resolve_left h, fun h h' => h'.asymm h⟩

theorem not_below {i k j : ℤ} (h1 : i < k) (h2 : k < j) :
    ¬Below K τ i k j ↔ Above K τ i k j :=
  ⟨fun h => (above_or_below K τ h1 h2).resolve_right h, fun h h' => h.asymm h'⟩

end Lax219221Proofs
