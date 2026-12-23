import KHoles.Signature

/-!
# Open pairs (Section 3 of the paper)
-/

namespace KHoles

variable (K : Kind) (τ : Signature)

/-- The leading term `g` of the function. -/
abbrev lead (i : ℤ) : ℤ := coeff τ K 0 i

/-- `i` belongs to the class `K_e`. -/
def InK (e : ℕ) (i : ℤ) : Prop := ∀ l < e, τ.s l i = -1

/-- The pair `i < j` is open down: every number between lies above it. -/
def OpenDown (i j : ℤ) : Prop := ∀ k, i < k → k < j → Above K τ i k j

/-- The pair `i < j` is open up: every number between lies below it. -/
def OpenUp (i j : ℤ) : Prop := ∀ k, i < k → k < j → Below K τ i k j

theorem openDown_neg {i j : ℤ} : OpenDown K τ.neg i j ↔ OpenUp K τ i j := by
  simp only [OpenDown, OpenUp, above_neg]

theorem lead_high {k : ℤ} (h : τ.s 0 k = 1) : 1 ≤ lead K τ k ∧ lead K τ k ≤ 3 := by
  rcases K with _ | _ | _
  · rcases τ.sign 1 k with h' | h' <;> simp [lead, coeff, h, h']
  · simp [lead, coeff, h]
  · simp [lead, coeff, h]

theorem lead_low {k : ℤ} (h : τ.s 0 k = -1) : -3 ≤ lead K τ k ∧ lead K τ k ≤ -1 := by
  rcases K with _ | _ | _
  · rcases τ.sign 1 k with h' | h' <;> simp [lead, coeff, h, h']
  · simp [lead, coeff, h]
  · simp [lead, coeff, h]

theorem lead_four {i j : ℤ} (h : (j - i) % 4 = 0) : lead K τ j = lead K τ i := by
  have h0 := τ.s0_eq (show (j - i) % 2 = 0 by omega)
  have h1 := τ.s1_eq h
  cases K <;> simp [lead, coeff, h0, h1]

/-- The leading term of `F` takes the values `±1` on one half and `±3` on the other half
of each parity class. -/
theorem leadF_two {i j : ℤ} (h : (j - i) % 4 = 2) :
    lead .F τ j = 4 * τ.s 0 i - lead .F τ i := by
  have h0 := τ.s0_eq (show (j - i) % 2 = 0 by omega)
  have h1 := τ.s1_neg h
  simp only [lead, coeff, Nat.mul_zero, Nat.zero_add, h0, h1]; ring

theorem lead_two_of_ne {i j : ℤ} (hK : K ≠ .F) (h : (j - i) % 2 = 0) :
    lead K τ j = lead K τ i := by
  have h0 := τ.s0_eq h
  cases K <;> simp_all [lead, coeff]

theorem inK_zero (i : ℤ) : InK τ 0 i := fun _ h => absurd h (by omega)

theorem inK_succ_half (e : ℕ) (c i : ℤ) :
    InK τ (e + 1) (c + 2 * i) ↔ τ.s 0 c = -1 ∧ InK (τ.half c) e i := by
  have h0 : τ.s 0 (c + 2 * i) = τ.s 0 c := τ.s0_eq (by omega)
  constructor
  · exact fun h => ⟨h0 ▸ h 0 (by omega), fun l hl => h (l + 1) (by omega)⟩
  · rintro ⟨h1, h2⟩ l hl
    cases l with
    | zero => rw [h0, h1]
    | succ l => exact h2 l (by omega)

theorem inK_mono {e e' : ℕ} {i : ℤ} (h : e ≤ e') (h' : InK τ e' i) : InK τ e i :=
  fun l hl => h' l (by omega)

theorem inK_add_mul {e : ℕ} {i n : ℤ} : InK τ e (i + 2 ^ e * n) ↔ InK τ e i := by
  refine forall₂_congr fun l hl => ?_
  obtain ⟨d, rfl⟩ : ∃ d, e = l + 1 + d := ⟨e - (l + 1), by omega⟩
  rw [show i + 2 ^ (l + 1 + d) * n = i + 2 ^ (l + 1) * (2 ^ d * n) by rw [pow_add]; ring,
    τ.even_mul]

/-- If the endpoints are low, a high number lies above the pair. -/
theorem above_of_high {i k j : ℤ} (h1 : i < k) (h2 : k < j) (hi : τ.s 0 i = -1)
    (hk : τ.s 0 k = 1) (hj : τ.s 0 j = -1) : Above K τ i k j := by
  have hp : (k - i) % 2 ≠ 0 := fun h => by have := τ.s0_eq h; omega
  rw [above_lead K τ h1 h2 (by omega), D]
  have a := lead_low K τ hi
  have b := lead_high K τ hk
  have c := lead_low K τ hj
  simp only [lead] at a b c
  nlinarith

theorem openDown_half {c i j : ℤ} (hc : τ.s 0 c = -1) :
    OpenDown K τ (c + 2 * i) (c + 2 * j) ↔ OpenDown K.next (τ.half c) i j := by
  constructor
  · intro h k h1 h2
    exact (above_half K τ c i k j).1 (h _ (by omega) (by omega))
  · intro h k h1 h2
    rcases Int.emod_two_eq_zero_or_one (k - c) with p | p
    · obtain ⟨k', rfl⟩ : ∃ k', k = c + 2 * k' := ⟨(k - c) / 2, by omega⟩
      exact (above_half K τ c i k' j).2 (h _ (by omega) (by omega))
    · refine above_of_high K τ h1 h2 ?_ ?_ ?_
      · rw [← hc]; exact τ.s0_eq (by omega)
      · rw [τ.s0_neg p, hc]; rfl
      · rw [← hc]; exact τ.s0_eq (by omega)

theorem not_openDown_odd {i j : ℤ} (h : 3 ≤ j - i) (hp : (j - i) % 2 = 1) :
    ¬OpenDown K τ i j := by
  intro H
  have key : ∀ k, i < k → k < j → 0 < D (coeff τ K 0) i k j := fun k h1 h2 =>
    (above_lead K τ h1 h2 (by omega)).1 (H k h1 h2)
  have hij := τ.s0_neg hp
  rcases τ.sign 0 i with hi | hi
  · -- `i` high, `j` low
    have a := lead_high K τ hi
    have b := lead_low K τ (k := j) (by rw [hij, hi])
    by_cases hK : K = .F
    · subst hK
      rcases (by omega : j - i = 3 ∨ 5 ≤ j - i) with h3 | h5
      · have h1 := key (j - 2) (by omega) (by omega)
        have h2 := leadF_two τ (i := j) (j := j - 2) (by omega)
        rw [hij, hi] at h2
        simp only [D, lead] at *
        rw [h2, h3, show j - (j - 2) = 2 by ring, show j - 2 - i = 1 by omega] at h1
        omega
      · have h1 := key (j - 4) (by omega) (by omega)
        have h2 := lead_four .F τ (i := j) (j := j - 4) (by omega)
        simp only [D, lead] at *
        rw [h2] at h1
        nlinarith
    · have h1 := key (j - 2) (by omega) (by omega)
      have h2 := lead_two_of_ne K τ (i := j) (j := j - 2) hK (by omega)
      simp only [D, lead] at *
      rw [h2] at h1
      nlinarith
  · have a := lead_low K τ hi
    have b := lead_high K τ (k := j) (by rw [hij, hi]; rfl)
    by_cases hK : K = .F
    · subst hK
      rcases (by omega : j - i = 3 ∨ 5 ≤ j - i) with h3 | h5
      · have h1 := key (i + 2) (by omega) (by omega)
        have h2 := leadF_two τ (i := i) (j := i + 2) (by omega)
        rw [hi] at h2
        simp only [D, lead] at *
        rw [h2, h3, show j - (i + 2) = 1 by omega, show i + 2 - i = 2 by ring] at h1
        omega
      · have h1 := key (i + 4) (by omega) (by omega)
        have h2 := lead_four .F τ (i := i) (j := i + 4) (by omega)
        simp only [D, lead] at *
        rw [h2] at h1
        nlinarith
    · have h1 := key (i + 2) (by omega) (by omega)
      have h2 := lead_two_of_ne K τ (i := i) (j := i + 2) hK (by omega)
      simp only [D, lead] at *
      rw [h2] at h1
      nlinarith

/-- Lemma 4(a). -/
theorem openDown_iff {i j : ℤ} (hij : i < j) :
    OpenDown K τ i j ↔ ∃ e : ℕ, j - i = 2 ^ e ∧ InK τ e i := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j - i).toNat = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing K τ i j with
  | _ n ih =>
    rcases Int.emod_two_eq_zero_or_one (j - i) with p | p
    · obtain ⟨j', rfl⟩ : ∃ j', j = i + 2 * j' := ⟨(j - i) / 2, by omega⟩
      rcases τ.sign 0 i with hi | hi
      · refine iff_of_false (fun H => ?_) ?_
        · have h1 := H (i + 1) (by omega) (by omega)
          rw [← not_below K τ (by omega) (by omega), ← above_neg] at h1
          refine h1 (above_of_high K τ.neg (by omega) (by omega) ?_ ?_ ?_)
          · simp [hi]
          · simp [τ.s0_neg (show (i + 1 - i) % 2 = 1 by omega), hi]
          · simp [τ.s0_eq (show (i + 2 * j' - i) % 2 = 0 by omega), hi]
        · rintro ⟨e, h1, h2⟩
          cases e with
          | zero => omega
          | succ e => have := h2 0 (by omega); omega
      · have h1 := openDown_half K τ (i := 0) (j := j') hi
        rw [mul_zero, add_zero] at h1
        rw [h1, ih (j' - 0).toNat (by omega) K.next (τ.half i) (by omega) rfl]
        constructor
        · rintro ⟨e, h2, h3⟩
          refine ⟨e + 1, by rw [pow_succ]; omega, ?_⟩
          have := (inK_succ_half τ e i 0).2 ⟨hi, h3⟩
          simpa using this
        · rintro ⟨e, h2, h3⟩
          cases e with
          | zero => omega
          | succ e =>
            refine ⟨e, by rw [pow_succ] at h2; omega, ?_⟩
            exact ((inK_succ_half τ e i 0).1 (by simpa using h3)).2
    · rcases (by omega : j - i = 1 ∨ 3 ≤ j - i) with h1 | h3
      · refine iff_of_true (fun k _ _ => by omega) ⟨0, by simpa using h1, inK_zero τ i⟩
      · refine iff_of_false (not_openDown_odd K τ h3 p) ?_
        rintro ⟨e, h1, -⟩
        cases e with
        | zero => omega
        | succ e => rw [pow_succ] at h1; omega

/-- Lemma 4(b), in the case that both pairs have the same length. -/
theorem above_mid (i : ℤ) (e : ℕ) (h : InK τ e i) :
    Above K τ i (i + 2 ^ e) (i + 2 ^ (e + 1)) ↔ ¬InK τ (e + 1) (i + 2 ^ e) := by
  induction e generalizing K τ i with
  | zero =>
    have h1 := τ.s0_neg (show (i + 1 - i) % 2 = 1 by omega)
    have h2 := τ.s0_eq (show (i + 2 - i) % 2 = 0 by omega)
    have e1 : InK τ 1 (i + 1) ↔ τ.s 0 (i + 1) = -1 :=
      ⟨fun h => h 0 (by omega), fun h l hl => by obtain rfl : l = 0 := by omega
                                                 exact h⟩
    simp only [pow_zero, zero_add, pow_one, e1]
    rcases τ.sign 0 i with hi | hi
    · refine iff_of_false ?_ (by simp [h1, hi])
      rw [not_above K τ (by omega) (by omega), ← above_neg]
      exact above_of_high K τ.neg (by omega) (by omega) (by simp [hi]) (by simp [h1, hi])
        (by simp [h2, hi])
    · refine iff_of_true ?_ (by simp [h1, hi])
      exact above_of_high K τ (by omega) (by omega) hi (by simp [h1, hi]) (by simp [h2, hi])
  | succ e ih =>
    have h0 := h 0 (by omega)
    have h' := ((inK_succ_half τ e i 0).1 (by simpa using h)).2
    have := ih K.next (τ.half i) 0 h'
    rw [zero_add, zero_add] at this
    have e1 : i + 2 ^ (e + 1) = i + 2 * 2 ^ e := by ring
    have e2 : i + 2 ^ (e + 1 + 1) = i + 2 * 2 ^ (e + 1) := by ring
    have h3 := above_half K τ i 0 (2 ^ e) (2 ^ (e + 1))
    rw [mul_zero, add_zero] at h3
    rw [e2, e1, h3, this, inK_succ_half]
    simp [h0]

/-- An open-down cap: every number between two elements lies above this pair. For finite sets this
says that the elements form a cap which has no other points on it or below it. In the paper caps
are sequences, and the condition is imposed on consecutive elements only; see `Caps.lean`. -/
def IsCap (S : Set ℤ) : Prop := ∀ i ∈ S, ∀ j ∈ S, i < j → OpenDown K τ i j

/-- An open-up cup. -/
def IsCup (S : Set ℤ) : Prop := ∀ i ∈ S, ∀ j ∈ S, i < j → OpenUp K τ i j

theorem isCap_neg {S : Set ℤ} : IsCap K τ.neg S ↔ IsCup K τ S := by
  simp only [IsCap, IsCup, openDown_neg]

theorem pow_two_add {a b c : ℕ} (h : (2 : ℤ) ^ a + 2 ^ b = 2 ^ c) : a = b ∧ c = a + 1 := by
  have h' : 2 ^ a + 2 ^ b = 2 ^ c := by exact_mod_cast h
  wlog hab : a ≤ b generalizing a b
  · have := this (a := b) (b := a) (by rw [add_comm]; exact h) (by rw [add_comm]; exact h')
      (by omega)
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hac : a < c := by
    by_contra hc
    have h1 := Nat.pow_le_pow_right (show 0 < 2 by omega) (not_lt.1 hc)
    have h2 : 0 < 2 ^ (a + d) := by positivity
    omega
  obtain ⟨f, rfl⟩ : ∃ f, c = a + 1 + f := ⟨c - (a + 1), by omega⟩
  have h2 : 0 < 2 ^ a := by positivity
  have h3 : 1 + 2 ^ d = 2 * 2 ^ f := by
    have : 2 ^ a * (1 + 2 ^ d) = 2 ^ a * (2 * 2 ^ f) := by
      rw [pow_add, pow_add, pow_add] at h'; rw [mul_add]; linarith
    exact Nat.eq_of_mul_eq_mul_left h2 this
  cases d with
  | zero =>
    cases f with
    | zero => exact ⟨rfl, rfl⟩
    | succ f => rw [pow_succ] at h3; have : 0 < 2 ^ f := by positivity
                omega
  | succ d => rw [pow_succ] at h3; omega

/-- Corollary 5: the caps with two elements. -/
theorem cap_two {i j : ℤ} (h : i < j) :
    IsCap K τ {i, j} ↔ ∃ e : ℕ, j = i + 2 ^ e ∧ InK τ e i := by
  have : (∃ e : ℕ, j = i + 2 ^ e ∧ InK τ e i) ↔ OpenDown K τ i j := by
    rw [openDown_iff K τ h]
    exact exists_congr fun e => and_congr_left' (by constructor <;> intro h <;> linarith)
  rw [this]
  constructor
  · exact fun H => H i (by simp) j (by simp) h
  · intro H a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | omega | exact H

/-- Corollary 5: the caps with three elements. -/
theorem cap_three {i j k : ℤ} (h : i < j) (h' : j < k) :
    IsCap K τ {i, j, k} ↔
      ∃ e : ℕ, j = i + 2 ^ e ∧ k = i + 2 ^ (e + 1) ∧ InK τ (e + 1) i := by
  constructor
  · intro H
    obtain ⟨a, ha, ha'⟩ := (openDown_iff K τ h).1 (H i (by simp) j (by simp) h)
    obtain ⟨b, hb, hb'⟩ := (openDown_iff K τ h').1 (H j (by simp) k (by simp) h')
    obtain ⟨c, hc, hc'⟩ := (openDown_iff K τ (h.trans h')).1
      (H i (by simp) k (by simp) (h.trans h'))
    obtain ⟨rfl, rfl⟩ := pow_two_add (a := a) (b := b) (c := c) (by linarith)
    exact ⟨a, by linarith, by linarith, hc'⟩
  · rintro ⟨e, rfl, rfl, he⟩
    have h1 : OpenDown K τ i (i + 2 ^ e) :=
      (openDown_iff K τ h).2 ⟨e, by ring, inK_mono τ (by omega) he⟩
    have h2 : OpenDown K τ (i + 2 ^ e) (i + 2 ^ (e + 1)) :=
      (openDown_iff K τ h').2 ⟨e, by ring, by
        have := inK_add_mul τ (e := e) (i := i) (n := 1)
        rw [mul_one] at this
        exact this.2 (inK_mono τ (by omega) he)⟩
    have h3 : OpenDown K τ i (i + 2 ^ (e + 1)) :=
      (openDown_iff K τ (h.trans h')).2 ⟨e + 1, by ring, he⟩
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd hab (lt_irrefl _) | exact absurd hab (by omega) | assumption

/-- Corollary 5: there are no caps with four elements. -/
theorem no_cap_four {i j k l : ℤ} (h1 : i < j) (h2 : j < k) (h3 : k < l) :
    ¬IsCap K τ {i, j, k, l} := by
  intro H
  have sub : ∀ {S : Set ℤ}, S ⊆ {i, j, k, l} → IsCap K τ S :=
    fun hS a ha b hb => H a (hS ha) b (hS hb)
  obtain ⟨a, ha, ha', -⟩ := (cap_three K τ h1 h2).1 (sub (by
    intro x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
  obtain ⟨b, hb, hb', -⟩ := (cap_three K τ h2 h3).1 (sub (by
    intro x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
  obtain ⟨c, hc, hc', -⟩ := (cap_three K τ h1 (h2.trans h3)).1 (sub (by
    intro x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
  have e1 : (2 : ℤ) ^ (b + 1) = 2 ^ c := by rw [pow_succ] at *; linarith
  have e2 : (2 : ℤ) ^ a = 2 ^ c := by linarith
  have e3 : (2 : ℤ) ^ (a + 1) = 2 * 2 ^ a := by ring
  have e4 : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
  have : (0 : ℤ) < 2 ^ b := by positivity
  linarith

end KHoles
