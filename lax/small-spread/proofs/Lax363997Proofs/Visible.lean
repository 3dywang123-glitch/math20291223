import Mathlib.Tactic

/-!
# Counting visible pairs

This file contains the combinatorial part of the proof of García's identities. Let `p` be the
leftmost point of a set, and let `q 1, …, q (n - 1)` be the other points, sorted by the slopes of the
lines through `p`. For `i < j < k` let `s i j k` be the statement that `q i`, `q j`, `q k` are
oriented counterclockwise. The triangle `p`, `q i`, `q j` is empty if and only if `Vis s i j`.
-/

namespace Lax363997Proofs

open Finset

/-- Among `s a b c`, `s a b d`, `s a c d`, `s b c d` there is at most one change of the truth value. -/
structure Signs (n : ℕ) (s : ℕ → ℕ → ℕ → Prop) : Prop where
  ax : ∀ {a b c d : ℕ}, 0 < a → a < b → b < c → c < d → d < n →
    ((s a b c → s a c d → s a b d) ∧ (¬ s a b c → ¬ s a c d → ¬ s a b d)) ∧
    ((s a b c → s b c d → s a b d) ∧ (¬ s a b c → ¬ s b c d → ¬ s a b d)) ∧
    ((s a b c → s b c d → s a c d) ∧ (¬ s a b c → ¬ s b c d → ¬ s a c d)) ∧
    ((s a b d → s b c d → s a c d) ∧ (¬ s a b d → ¬ s b c d → ¬ s a c d))

variable {n : ℕ} {s : ℕ → ℕ → ℕ → Prop}

/-- The points between `i` and `j` are beyond the line through `q i` and `q j`. -/
def Vis (s : ℕ → ℕ → ℕ → Prop) (i j : ℕ) : Prop := i < j ∧ ∀ k, i < k → k < j → s i k j

/-- No point `q a` with `a < i` can be added. -/
def NoLeft (s : ℕ → ℕ → ℕ → Prop) (i j : ℕ) : Prop := ∀ a, 0 < a → a < i → ¬ s a i j

/-- No point `q b` with `j < b` can be added. -/
def NoRight (n : ℕ) (s : ℕ → ℕ → ℕ → Prop) (i j : ℕ) : Prop := ∀ b, j < b → b < n → ¬ s i j b

theorem Vis.trans (hs : Signs n s) {a i j : ℕ} (ha : 0 < a) (h1 : Vis s a i) (h2 : Vis s i j)
    (hj : j < n) (h : s a i j) : Vis s a j := by
  refine ⟨h1.1.trans h2.1, fun k hak hkj => ?_⟩
  rcases lt_trichotomy k i with hk | rfl | hk
  · exact (hs.ax ha hak hk h2.1 hj).1.1 (h1.2 k hak hk) h
  · exact h
  · exact (hs.ax ha h1.1 hk hkj hj).2.2.2.1 h (h2.2 k hk hkj)

theorem exists_left (hs : Signs n s) {i j : ℕ} (hij : i < j) (hj : j < n) (h : ¬ NoLeft s i j) :
    ∃ a, 0 < a ∧ a < i ∧ Vis s a i ∧ s a i j := by
  classical
  unfold NoLeft at h
  push Not at h
  obtain ⟨a₀, h0, h1, h2⟩ := h
  obtain ⟨a, ha, hmax⟩ := ((range i).filter fun a => 0 < a ∧ s a i j).exists_max_image id
    ⟨a₀, by simp [h0, h1, h2]⟩
  rw [mem_filter, mem_range] at ha
  refine ⟨a, ha.2.1, ha.1, ⟨ha.1, fun k hak hki => ?_⟩, ha.2.2⟩
  have hk : ¬ s k i j := fun hk =>
    absurd (hmax k (by simp [hki, hk, ha.2.1.trans hak])) (by simpa using hak)
  by_contra hcon
  exact (hs.ax ha.2.1 hak hki hij hj).2.2.1.2 hcon hk ha.2.2

theorem exists_right (hs : Signs n s) {i j : ℕ} (hi : 0 < i) (hij : i < j)
    (h : ¬ NoRight n s i j) : ∃ b, j < b ∧ b < n ∧ Vis s j b ∧ s i j b := by
  classical
  unfold NoRight at h
  push Not at h
  obtain ⟨b₀, h0, h1, h2⟩ := h
  obtain ⟨b, hb, hmin⟩ := ((range n).filter fun b => j < b ∧ s i j b).exists_min_image id
    ⟨b₀, by simp [h0, h1, h2]⟩
  rw [mem_filter, mem_range] at hb
  refine ⟨b, hb.2.1, hb.1, ⟨hb.2.1, fun k hjk hkb => ?_⟩, hb.2.2⟩
  have hk : ¬ s i j k := fun hk =>
    absurd (hmin k (by simp [hjk, hk, hkb.trans hb.1])) (by simpa using hkb)
  by_contra hcon
  exact (hs.ax hi hij hjk hkb hb.1).2.1.2 hk hcon hb.2.2

theorem left_unique {i i' j : ℕ} (hi : 0 < i) (hi' : 0 < i') (h1 : Vis s i j) (h2 : Vis s i' j)
    (h3 : NoLeft s i j) (h4 : NoLeft s i' j) : i = i' := by
  rcases lt_trichotomy i i' with h | h | h
  · exact absurd (h1.2 i' h h2.1) (h4 i hi h)
  · exact h
  · exact absurd (h2.2 i h h1.1) (h3 i' hi' h)

theorem right_unique {i j j' : ℕ} (hj : j < n) (hj' : j' < n) (h1 : Vis s i j) (h2 : Vis s i j')
    (h3 : NoRight n s i j) (h4 : NoRight n s i j') : j = j' := by
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd (h2.2 j h1.1 h) (h3 j' h hj')
  · exact h
  · exact absurd (h1.2 j' h2.1 h) (h4 j h hj)

theorem exists_noLeft (hs : Signs n s) {j : ℕ} (h1 : 1 < j) (hj : j < n) :
    ∃ i, 0 < i ∧ Vis s i j ∧ NoLeft s i j := by
  classical
  have hex : ∃ i, 0 < i ∧ Vis s i j := ⟨j - 1, by omega, by omega, fun k hk hk' => by omega⟩
  obtain ⟨hi, hv⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hi, hv, ?_⟩
  by_contra hcon
  obtain ⟨a, ha, hai, h2, h3⟩ := exists_left hs hv.1 hj hcon
  exact Nat.find_min hex hai ⟨ha, h2.trans hs ha hv hj h3⟩

theorem exists_noRight (hs : Signs n s) {i : ℕ} (hi : 0 < i) (h1 : i + 1 < n) :
    ∃ j, j < n ∧ Vis s i j ∧ NoRight n s i j := by
  classical
  obtain ⟨j, hj, hmax⟩ := ((range n).filter fun j => Vis s i j).exists_max_image id
    ⟨i + 1, mem_filter.2 ⟨mem_range.2 h1, by omega, fun k hk hk' => by omega⟩⟩
  rw [mem_filter, mem_range] at hj
  refine ⟨j, hj.1, hj.2, ?_⟩
  by_contra hcon
  obtain ⟨b, hjb, hb, h2, h3⟩ := exists_right hs hi hj.2.1 hcon
  exact absurd (hmax b (by simp [hb, hj.2.trans hs hi h2 hb h3])) (by simpa using hjb)

/-! ### Pairs -/

open Classical in
/-- The pairs `i < j` for which the triangle `p`, `q i`, `q j` is empty. -/
noncomputable def pairs (n : ℕ) (s : ℕ → ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  (Ioo 0 n ×ˢ Ioo 0 n).filter fun e => Vis s e.1 e.2

theorem mem_pairs {i j : ℕ} : (i, j) ∈ pairs n s ↔ 0 < i ∧ j < n ∧ Vis s i j := by
  simp only [pairs, mem_filter, mem_product, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    exact ⟨h1, h4, h5⟩
  · rintro ⟨h1, h2, h3⟩
    have := h3.1
    exact ⟨⟨⟨h1, by omega⟩, by omega, h2⟩, h3⟩

open Classical in
/-- The number of pairs to which no point can be added, on either side. -/
noncomputable def facing (n : ℕ) (s : ℕ → ℕ → ℕ → Prop) : ℕ :=
  ((pairs n s).filter fun e => NoLeft s e.1 e.2 ∧ NoRight n s e.1 e.2).card

open Classical in
theorem card_noLeft (hs : Signs n s) :
    ((pairs n s).filter fun e => NoLeft s e.1 e.2).card = n - 2 := by
  have h : ∀ j, ∃ i, 1 < j → j < n → 0 < i ∧ Vis s i j ∧ NoLeft s i j := by
    intro j
    by_cases h : 1 < j ∧ j < n
    · obtain ⟨i, hi⟩ := exists_noLeft hs h.1 h.2
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose l hl using h
  rw [show n - 2 = (Ioo 1 n).card by simp; omega]
  symm
  refine card_bij (fun j _ => (l j, j)) ?_ ?_ ?_
  · intro j hj
    rw [mem_Ioo] at hj
    obtain ⟨h1, h2, h3⟩ := hl j hj.1 hj.2
    exact mem_filter.2 ⟨mem_pairs.2 ⟨h1, hj.2, h2⟩, h3⟩
  · intro j _ j' _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨i, j⟩ h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨h3, h4, h5⟩ := mem_pairs.1 h1
    have h6 : 1 < j := by have := h5.1; omega
    obtain ⟨h7, h8, h9⟩ := hl j h6 h4
    exact ⟨j, mem_Ioo.2 ⟨h6, h4⟩, by rw [left_unique h7 h3 h8 h5 h9 h2]⟩

theorem exists_r (hs : Signs n s) :
    ∃ r : ℕ → ℕ, ∀ i, 0 < i → i + 1 < n → r i < n ∧ Vis s i (r i) ∧ NoRight n s i (r i) := by
  have h : ∀ i, ∃ j, 0 < i → i + 1 < n → j < n ∧ Vis s i j ∧ NoRight n s i j := by
    intro i
    by_cases h : 0 < i ∧ i + 1 < n
    · obtain ⟨j, hj⟩ := exists_noRight hs h.1 h.2
      exact ⟨j, fun _ _ => hj⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose r hr using h
  exact ⟨r, hr⟩

open Classical in
theorem card_noRight (hs : Signs n s) :
    ((pairs n s).filter fun e => NoRight n s e.1 e.2).card = n - 2 := by
  obtain ⟨r, hr⟩ := exists_r hs
  rw [show n - 2 = (Ioo 0 (n - 1)).card by simp; omega]
  symm
  refine card_bij (fun i _ => (i, r i)) ?_ ?_ ?_
  · intro i hi
    rw [mem_Ioo] at hi
    obtain ⟨h1, h2, h3⟩ := hr i hi.1 (by omega)
    exact mem_filter.2 ⟨mem_pairs.2 ⟨hi.1, h1, h2⟩, h3⟩
  · intro j _ j' _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨i, j⟩ h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨h3, h4, h5⟩ := mem_pairs.1 h1
    have h6 : i + 1 < n := by have := h5.1; omega
    obtain ⟨h7, h8, h9⟩ := hr i h3 h6
    exact ⟨i, mem_Ioo.2 ⟨h3, by omega⟩, by rw [right_unique h7 h4 h8 h5 h9 h2]⟩

open Classical in
/-- The identity for empty triangles. -/
theorem card_pairs (hs : Signs n s) :
    (pairs n s).card + facing n s =
      ((pairs n s).filter fun e => ¬ NoLeft s e.1 e.2 ∧ ¬ NoRight n s e.1 e.2).card +
        2 * (n - 2) := by
  have h1 := card_noLeft hs
  have h2 := card_noRight hs
  have h3 := card_filter_add_card_filter_not (s := pairs n s) fun e => NoLeft s e.1 e.2
  have h4 := card_filter_add_card_filter_not (s := (pairs n s).filter fun e => ¬ NoLeft s e.1 e.2)
    fun e => NoRight n s e.1 e.2
  have h5 := card_filter_add_card_filter_not (s := (pairs n s).filter fun e => NoRight n s e.1 e.2)
    fun e => NoLeft s e.1 e.2
  rw [filter_filter, filter_filter] at h4 h5
  have h6 : (pairs n s).filter (fun e => NoRight n s e.1 e.2 ∧ ¬ NoLeft s e.1 e.2) =
      (pairs n s).filter fun e => ¬ NoLeft s e.1 e.2 ∧ NoRight n s e.1 e.2 :=
    filter_congr fun e _ => and_comm
  have h7 : (pairs n s).filter (fun e => NoRight n s e.1 e.2 ∧ NoLeft s e.1 e.2) =
      (pairs n s).filter fun e => NoLeft s e.1 e.2 ∧ NoRight n s e.1 e.2 :=
    filter_congr fun e _ => and_comm
  rw [h6, h7] at h5
  unfold facing
  omega

/-! ### Triples -/

open Classical in
/-- The triples `i < j < k` for which `p`, `q i`, `q j`, `q k` are the vertices of an empty convex
quadrilateral. -/
noncomputable def triples (n : ℕ) (s : ℕ → ℕ → ℕ → Prop) : Finset (ℕ × ℕ × ℕ) :=
  (Ioo 0 n ×ˢ Ioo 0 n ×ˢ Ioo 0 n).filter fun t =>
    Vis s t.1 t.2.1 ∧ Vis s t.2.1 t.2.2 ∧ s t.1 t.2.1 t.2.2

theorem mem_triples {i j k : ℕ} :
    (i, j, k) ∈ triples n s ↔ 0 < i ∧ k < n ∧ Vis s i j ∧ Vis s j k ∧ s i j k := by
  simp only [triples, mem_filter, mem_product, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, -, -, h4⟩, h5⟩
    exact ⟨h1, h4, h5⟩
  · rintro ⟨h1, h2, h3⟩
    have := h3.1.1
    have := h3.2.1.1
    exact ⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩, by omega, h2⟩, h3⟩

open Classical in
/-- The identity for empty convex quadrilaterals. -/
theorem card_triples (hs : Signs n s) (hn : 3 ≤ n) :
    (triples n s).card + facing n s =
      ((triples n s).filter fun t => ¬ NoLeft s t.1 t.2.1 ∨ ¬ NoRight n s t.2.1 t.2.2).card +
        (n - 2) := by
  obtain ⟨r, hr⟩ := exists_r hs
  have h : ∀ j, ∃ i, 1 < j → j < n → 0 < i ∧ Vis s i j ∧ NoLeft s i j := by
    intro j
    by_cases h : 1 < j ∧ j < n
    · obtain ⟨i, hi⟩ := exists_noLeft hs h.1 h.2
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose l hl using h
  -- the triples to which no point can be added
  have h1 : ((triples n s).filter fun t => ¬ (¬ NoLeft s t.1 t.2.1 ∨ ¬ NoRight n s t.2.1 t.2.2)).card =
      ((Ioo 1 (n - 1)).filter fun j => s (l j) j (r j)).card := by
    symm
    refine card_bij (fun j _ => (l j, j, r j)) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj, hsj⟩ := mem_filter.1 hj
      rw [mem_Ioo] at hj
      obtain ⟨a1, a2, a3⟩ := hl j hj.1 (by omega)
      obtain ⟨b1, b2, b3⟩ := hr j (by omega) (by omega)
      refine mem_filter.2 ⟨mem_triples.2 ⟨a1, b1, a2, b2, hsj⟩, ?_⟩
      rw [not_or, not_not, not_not]
      exact ⟨a3, b3⟩
    · intro j _ j' _ h
      exact (Prod.mk.inj (Prod.mk.inj h).2).1
    · rintro ⟨i, j, k⟩ h
      obtain ⟨h1, h2⟩ := mem_filter.1 h
      rw [not_or, not_not, not_not] at h2
      obtain ⟨h3, h4, h5, h6, h7⟩ := mem_triples.1 h1
      have h8 : 1 < j := by have := h5.1; omega
      have h9 : j < n - 1 := by have := h6.1; omega
      obtain ⟨a1, a2, a3⟩ := hl j h8 (by omega)
      obtain ⟨b1, b2, b3⟩ := hr j (by omega) (by omega)
      have e1 := left_unique a1 h3 a2 h5 a3 h2.1
      have e2 := right_unique b1 h4 b2 h6 b3 h2.2
      refine ⟨j, mem_filter.2 ⟨mem_Ioo.2 ⟨h8, h9⟩, ?_⟩, ?_⟩
      · rw [e1, e2]; exact h7
      · rw [e1, e2]
  -- the pairs to which no point can be added
  have h2 : facing n s = ((Ioo 0 (n - 1)).filter fun i => i = 1 ∨ ¬ s (l i) i (r i)).card := by
    symm
    refine card_bij (fun i _ => (i, r i)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi, hsi⟩ := mem_filter.1 hi
      rw [mem_Ioo] at hi
      obtain ⟨b1, b2, b3⟩ := hr i hi.1 (by omega)
      refine mem_filter.2 ⟨mem_pairs.2 ⟨hi.1, b1, b2⟩, ?_, b3⟩
      rcases hsi with rfl | hsi
      · intro a ha ha'
        omega
      · by_cases h1 : i = 1
        · intro a ha ha'
          omega
        obtain ⟨a1, a2, a3⟩ := hl i (by omega) (by omega)
        intro x hx hxi hcon
        rcases lt_trichotomy x (l i) with h | h | h
        · exact (hs.ax hx h a2.1 b2.1 b1).2.2.1.2 (a3 x hx h) hsi hcon
        · rw [h] at hcon
          exact hsi hcon
        · exact hsi ((hs.ax a1 h hxi b2.1 b1).2.2.1.1 (a2.2 x h hxi) hcon)
    · intro j _ j' _ h
      exact (Prod.mk.inj h).1
    · rintro ⟨i, j⟩ h
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
      obtain ⟨h4, h5, h6⟩ := mem_pairs.1 h1
      have h7 : i < n - 1 := by have := h6.1; omega
      obtain ⟨b1, b2, b3⟩ := hr i h4 (by omega)
      refine ⟨i, mem_filter.2 ⟨mem_Ioo.2 ⟨h4, h7⟩, ?_⟩, by rw [right_unique b1 h5 b2 h6 b3 h3]⟩
      by_cases h8 : i = 1
      · exact Or.inl h8
      · right
        obtain ⟨a1, a2, a3⟩ := hl i (by omega) (by omega)
        rw [right_unique b1 h5 b2 h6 b3 h3]
        exact h2 _ a1 a2.1
  have h3 : ((Ioo 0 (n - 1)).filter fun i => i = 1 ∨ ¬ s (l i) i (r i)) =
      insert 1 ((Ioo 1 (n - 1)).filter fun i => ¬ s (l i) i (r i)) := by
    ext i
    simp only [mem_filter, mem_Ioo, mem_insert]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl h2
      · by_cases h3 : i = 1
        · exact Or.inl h3
        · exact Or.inr ⟨⟨by omega, h1.2⟩, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
      · exact ⟨⟨by omega, h1.2⟩, Or.inr h2⟩
  rw [h3, card_insert_of_notMem (by simp)] at h2
  have h4 := card_filter_add_card_filter_not (s := triples n s)
    fun t => ¬ NoLeft s t.1 t.2.1 ∨ ¬ NoRight n s t.2.1 t.2.2
  have h5 := card_filter_add_card_filter_not (s := Ioo 1 (n - 1)) fun j => s (l j) j (r j)
  have h6 : (Ioo 1 (n - 1)).card = n - 3 := by simp; omega
  omega

end Lax363997Proofs
