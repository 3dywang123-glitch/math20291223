import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Parity

/-!
# Signatures and the functions `F`, `F'`, `H` (Sections 2 and 3 of the paper)

The three functions are power series in `δ`, and only the orientations of triples for all
sufficiently small `δ > 0` matter. We keep the list of coefficients of the series and define
"above" by the sign of the first non-zero coefficient of the determinant. That this is the
same as "above" for the real functions with small `δ` is proved in `Real.lean`.
-/

namespace KHoles

/-- A signature: signs `τ_l(i)` with `τ_l(i + 2^l) = -τ_l(i)`. -/
structure Signature where
  /-- The sign `τ_l(i)`. -/
  s : ℕ → ℤ → ℤ
  sign : ∀ l i, s l i = 1 ∨ s l i = -1
  anti : ∀ l i, s l (i + 2 ^ l) = -s l i

namespace Signature

variable (τ : Signature)

theorem period (l : ℕ) (i : ℤ) : τ.s l (i + 2 ^ (l + 1)) = τ.s l i := by
  have h : i + 2 ^ (l + 1) = i + 2 ^ l + 2 ^ l := by ring
  rw [h, τ.anti, τ.anti, neg_neg]

theorem even_mul (l : ℕ) (i n : ℤ) : τ.s l (i + 2 ^ (l + 1) * n) = τ.s l i := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← τ.period l (i + 2 ^ (l + 1) * n)]; congr 1; ring
  | pred n ih =>
    rw [← ih, ← τ.period l (i + 2 ^ (l + 1) * (-n - 1))]; congr 1; ring

theorem odd_mul (l : ℕ) (i n : ℤ) : τ.s l (i + 2 ^ l * (2 * n + 1)) = -τ.s l i := by
  have h : i + 2 ^ l * (2 * n + 1) = i + 2 ^ l + 2 ^ (l + 1) * n := by ring
  rw [h, τ.even_mul, τ.anti]

/-- The restriction `τ^{x,a}` with `a = 2^r (2 n + 1)`; see (6) in the paper. -/
def restrict (x : ℤ) (r : ℕ) (n : ℤ) : Signature where
  s l i := τ.s (r + l) (x + i * (2 ^ r * (2 * n + 1)))
  sign l i := τ.sign _ _
  anti l i := by
    have h : x + (i + 2 ^ l) * (2 ^ r * (2 * n + 1))
        = x + i * (2 ^ r * (2 * n + 1)) + 2 ^ (r + l) * (2 * n + 1) := by
      rw [pow_add]; ring
    rw [h, τ.odd_mul]

/-- The restriction `τ^{c,2}` to a parity class. -/
def half (c : ℤ) : Signature where
  s l i := τ.s (l + 1) (c + 2 * i)
  sign l i := τ.sign _ _
  anti l i := by
    have h : c + 2 * (i + 2 ^ l) = c + 2 * i + 2 ^ (l + 1) := by rw [pow_succ]; ring
    rw [h, τ.anti]

/-- The signature `-τ`. -/
def neg : Signature where
  s l i := -τ.s l i
  sign l i := by rcases τ.sign l i with h | h <;> simp [h]
  anti l i := by rw [τ.anti]

/-- The reflected signature `i ↦ τ_l(t - i)`. -/
def refl (t : ℤ) : Signature where
  s l i := τ.s l (t - i)
  sign l i := τ.sign _ _
  anti l i := by
    have h : t - i = t - (i + 2 ^ l) + 2 ^ l := by ring
    rw [h, τ.anti, neg_neg]

@[simp] theorem half_s (c : ℤ) (l : ℕ) (i : ℤ) : (τ.half c).s l i = τ.s (l + 1) (c + 2 * i) := rfl
@[simp] theorem neg_s (l : ℕ) (i : ℤ) : τ.neg.s l i = -τ.s l i := rfl
@[simp] theorem refl_s (t : ℤ) (l : ℕ) (i : ℤ) : (τ.refl t).s l i = τ.s l (t - i) := rfl

@[ext] theorem ext' {σ τ : Signature} (h : ∀ l i, σ.s l i = τ.s l i) : σ = τ := by
  cases σ; cases τ; congr; funext l i; exact h l i

@[simp] theorem neg_neg' : τ.neg.neg = τ := by ext l i; simp

theorem half_neg (c : ℤ) : τ.neg.half c = (τ.half c).neg := rfl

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

theorem s0_eq {i j : ℤ} (h : (j - i) % 2 = 0) : τ.s 0 j = τ.s 0 i := τ.s_eq (by simpa using h)
theorem s0_neg {i j : ℤ} (h : (j - i) % 2 = 1) : τ.s 0 j = -τ.s 0 i := τ.s_neg (by simpa using h)
theorem s1_eq {i j : ℤ} (h : (j - i) % 4 = 0) : τ.s 1 j = τ.s 1 i := τ.s_eq (by simpa using h)
theorem s1_neg {i j : ℤ} (h : (j - i) % 4 = 2) : τ.s 1 j = -τ.s 1 i := τ.s_neg (by simpa using h)

end Signature

/-- The three types of functions: `F_τ`, `F'_τ` (here `G`) and `H_τ`. -/
inductive Kind | F | G | H
  deriving DecidableEq

/-- The type of the restriction to a parity class. -/
def Kind.next : Kind → Kind
  | .F => .G
  | .G => .F
  | .H => .H

/-- The coefficient of `δ^n` in the function of the given type; see (7) in the paper. -/
def coeff (τ : Signature) : Kind → ℕ → ℤ → ℤ
  | .F, n, i => 2 * τ.s (2 * n) i + τ.s (2 * n + 1) i
  | .G, 0, i => τ.s 0 i
  | .G, n + 1, i => 2 * τ.s (2 * n + 1) i + τ.s (2 * n + 2) i
  | .H, n, i => τ.s n i

/-- `(j - i)` times the height of the point `(k, u k)` over the line through
`(i, u i)` and `(j, u j)`. -/
def D (u : ℤ → ℤ) (i k j : ℤ) : ℤ := u k * (j - i) - u i * (j - k) - u j * (k - i)

/-- The first non-zero term of the sequence is positive. -/
def LexPos (d : ℕ → ℤ) : Prop := ∃ n, (∀ m < n, d m = 0) ∧ 0 < d n

/-- `k` lies above the pair `i j`, for small `δ`. -/
def Above (K : Kind) (τ : Signature) (i k j : ℤ) : Prop :=
  LexPos fun n => D (coeff τ K n) i k j

/-- `k` lies below the pair `i j`, for small `δ`. -/
def Below (K : Kind) (τ : Signature) (i k j : ℤ) : Prop :=
  LexPos fun n => -D (coeff τ K n) i k j

theorem LexPos.asymm {d : ℕ → ℤ} (h : LexPos d) (h' : LexPos fun n => -d n) : False := by
  obtain ⟨n, h1, h2⟩ := h
  obtain ⟨m, h3, h4⟩ := h'
  rcases lt_trichotomy n m with h | h | h
  · have := h3 n h; simp only at this; omega
  · subst h; simp only at h4; omega
  · have := h1 m h; simp only at h4; omega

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

theorem below_refl {t i k j : ℤ} :
    Below K (τ.refl t) i k j ↔ Below K τ (t - j) (t - k) (t - i) := by
  rw [← above_neg, ← above_neg, ← above_refl]; rfl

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
theorem lead_ne_zero {i k j : ℤ} (h1 : i < k) (h2 : k < j)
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

theorem above_lead {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬((k - i) % 2 = 0 ∧ (j - k) % 2 = 0)) :
    Above K τ i k j ↔ 0 < D (coeff τ K 0) i k j :=
  lexPos_lead (lead_ne_zero K τ h1 h2 h)

theorem below_lead {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬((k - i) % 2 = 0 ∧ (j - k) % 2 = 0)) :
    Below K τ i k j ↔ D (coeff τ K 0) i k j < 0 := by
  have := lead_ne_zero K τ h1 h2 h
  exact (lexPos_lead (d := fun n => -D (coeff τ K n) i k j) (by simpa using this)).trans (by simp)

/-- Lemma 3: no three points are collinear. -/
theorem above_or_below {i k j : ℤ} (h1 : i < k) (h2 : k < j) :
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
    · rw [above_lead K τ h1 h2 h, below_lead K τ h1 h2 h]
      have := lead_ne_zero K τ h1 h2 h
      omega

theorem not_above {i k j : ℤ} (h1 : i < k) (h2 : k < j) :
    ¬Above K τ i k j ↔ Below K τ i k j :=
  ⟨fun h => (above_or_below K τ h1 h2).resolve_left h, fun h h' => h'.asymm h⟩

theorem not_below {i k j : ℤ} (h1 : i < k) (h2 : k < j) :
    ¬Below K τ i k j ↔ Above K τ i k j :=
  ⟨fun h => (above_or_below K τ h1 h2).resolve_right h, fun h h' => h.asymm h'⟩

end KHoles
