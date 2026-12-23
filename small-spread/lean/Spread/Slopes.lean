import Spread.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Sorting points around the leftmost point

The points of a set are sorted by the slopes of the lines through the leftmost point (`Conf`,
`exists_conf`). This is used for the proof of Harborth's theorem and for the identities of García.
-/

namespace Spread

/-- The determinant of two vectors of the plane. -/
def det (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The point `p` lies to the left of `q`, or below `q` on the same vertical line. -/
def Before (p q : Plane) : Prop := p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

/-- If the determinant of `a - p` and `b - p` is zero, then `p`, `a`, `b` are collinear. -/
lemma collinear_of_det_eq_zero {p a b : Plane} (ha : a ≠ p) (h : det (a - p) (b - p) = 0) :
    Collinear ℝ ({p, a, b} : Set Plane) := by
  have h0 : (a 0 - p 0) * (b 1 - p 1) - (a 1 - p 1) * (b 0 - p 0) = 0 := h
  have hne : a 0 - p 0 ≠ 0 ∨ a 1 - p 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine ha (PiLp.ext fun i => ?_)
    fin_cases i
    · exact sub_eq_zero.1 hcon.1
    · exact sub_eq_zero.1 hcon.2
  have hb : ∃ r : ℝ, b = r • (a - p) + p := by
    rcases hne with h1 | h1
    · refine ⟨(b 0 - p 0) / (a 0 - p 0), PiLp.ext fun i => ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp
        ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp
        linarith
    · refine ⟨(b 1 - p 1) / (a 1 - p 1), PiLp.ext fun i => ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp
        linarith
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp
        ring
  obtain ⟨r, hr⟩ := hb
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  refine ⟨a - p, fun x hx => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨r, hr⟩

/-- The slope of the line from `p` to `x`; it is `⊤` for a vertical line. -/
noncomputable def slopeTop (p x : Plane) : WithTop ℝ :=
  if x 0 - p 0 = 0 then ⊤ else (((x 1 - p 1) / (x 0 - p 0) : ℝ) : WithTop ℝ)

lemma det_pos_of_slope_le {H : Finset Plane} (hH : GeneralPosition H) {p a b : Plane}
    (hp : p ∈ H) (ha : a ∈ H) (hb : b ∈ H) (hap : a ≠ p) (hbp : b ≠ p) (hab : a ≠ b)
    (h1 : Before p a) (h2 : Before p b) (h : slopeTop p a ≤ slopeTop p b) :
    0 < det (a - p) (b - p) := by
  have hne : det (a - p) (b - p) ≠ 0 := fun h0 =>
    hH p hp a ha b hb hap.symm hbp.symm hab (collinear_of_det_eq_zero hap h0)
  have hdet : det (a - p) (b - p) = (a 0 - p 0) * (b 1 - p 1) - (a 1 - p 1) * (b 0 - p 0) := rfl
  rcases h1 with h1 | ⟨h1, h1'⟩
  · rcases h2 with h2 | ⟨h2, h2'⟩
    · have ha0 : 0 < a 0 - p 0 := sub_pos.2 h1
      have hb0 : 0 < b 0 - p 0 := sub_pos.2 h2
      unfold slopeTop at h
      rw [ite_eq_right ha0.ne', ite_eq_right hb0.ne', WithTop.coe_le_coe, div_le_div_iff₀ ha0 hb0] at h
      refine lt_of_le_of_ne ?_ hne.symm
      rw [hdet]
      linarith
    · rw [hdet, ← h2, sub_self, mul_zero, sub_zero]
      exact mul_pos (sub_pos.2 h1) (sub_pos.2 h2')
  · exfalso
    have ha0 : a 0 - p 0 = 0 := by rw [h1, sub_self]
    have hb0 : b 0 - p 0 = 0 := by
      by_contra hb0
      unfold slopeTop at h
      rw [ite_eq_left ha0, ite_eq_right hb0, top_le_iff] at h
      exact WithTop.coe_ne_top h
    exact hne (by rw [hdet, ha0, hb0]; ring)

/-! ### Orientations -/

/-- Twice the signed area of the triangle `a`, `b`, `c`. -/
def cr (a b c : Plane) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- `p` lies in the interior of the triangle `a`, `b`, `c`. -/
def Ins (p a b c : Plane) : Prop :=
  (0 < cr a b p ∧ 0 < cr b c p ∧ 0 < cr c a p) ∨ (cr a b p < 0 ∧ cr b c p < 0 ∧ cr c a p < 0)

theorem cr_rot (a b c : Plane) : cr b c a = cr a b c := by unfold cr; ring

theorem cr_swap (a b c : Plane) : cr b a c = -cr a b c := by unfold cr; ring

theorem cr_swap' (a b c : Plane) : cr a c b = -cr a b c := by unfold cr; ring

theorem Ins.rot {p a b c : Plane} (h : Ins p a b c) : Ins p b c a := by
  unfold Ins at *; tauto

theorem Ins.swap {p a b c : Plane} (h : Ins p a b c) : Ins p b a c := by
  unfold Ins at *
  rw [cr_swap a b p, cr_swap c a p, cr_swap b c p]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · left; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The points `q 0, …, q (n - 1)` are in general position, `q 0` is the leftmost one, and the
others are sorted by the slopes of the lines through `q 0`. -/
structure Conf (n : ℕ) (q : ℕ → Plane) : Prop where
  ne : ∀ {a b c : ℕ}, a < n → b < n → c < n → a ≠ b → a ≠ c → b ≠ c →
    cr (q a) (q b) (q c) ≠ 0
  pos : ∀ {i j : ℕ}, 0 < i → i < j → j < n → 0 < cr (q 0) (q i) (q j)
  before : ∀ {i : ℕ}, 0 < i → i < n → Before (q 0) (q i)

theorem bary (a b c o y x : Plane) :
    cr b c x * cr o y a + cr c a x * cr o y b + cr a b x * cr o y c = cr a b c * cr o y x := by
  unfold cr; ring

theorem cr_self (a b : Plane) : cr a b b = 0 := by unfold cr; ring

theorem cr_self' (a b : Plane) : cr a b a = 0 := by unfold cr; ring

theorem cr_self'' (a b : Plane) : cr a a b = 0 := by unfold cr; ring

/-- A point in the triangle `a < b < c` lies between `a` and `c`. -/
theorem ins_between {n : ℕ} {q : ℕ → Plane} (hq : Conf n q) {a b c x : ℕ} (hab : a < b)
    (hbc : b < c) (hc : c < n) (hx : x < n) (h : Ins (q x) (q a) (q b) (q c)) : a < x ∧ x < c ∧ x ≠ b := by
  have xa : x ≠ a := by
    rintro rfl
    rcases h with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> rw [cr_self'] at h <;> exact lt_irrefl _ h
  have xb : x ≠ b := by
    rintro rfl
    rcases h with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> rw [cr_self] at h <;> exact lt_irrefl _ h
  have xc : x ≠ c := by
    rintro rfl
    rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [cr_self] at h <;> exact lt_irrefl _ h
  have key := bary (q a) (q b) (q c) (q 0) (q x) (q x)
  rw [cr_self, mul_zero] at key
  refine ⟨?_, ?_, xb⟩
  · by_contra h0
    have xa' : x < a := by omega
    rcases Nat.eq_zero_or_pos x with rfl | x0
    · have h1 : 0 < cr (q a) (q b) (q 0) := by
        rw [cr_rot]; exact hq.pos xa' hab (by omega)
      have h2 : cr (q c) (q a) (q 0) < 0 := by
        rw [cr_rot, cr_swap']; have := hq.pos xa' (hab.trans hbc) hc; linarith
      rcases h with ⟨-, -, h⟩ | ⟨h, -, -⟩ <;> linarith
    · have ga := hq.pos x0 xa' (by omega)
      have gb := hq.pos x0 (xa'.trans hab) (by omega)
      have gc := hq.pos x0 (xa'.trans (hab.trans hbc)) hc
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have := mul_pos h2 ga; have := mul_pos h3 gb; have := mul_pos h1 gc; linarith
      · have := mul_pos (neg_pos.2 h2) ga; have := mul_pos (neg_pos.2 h3) gb
        have := mul_pos (neg_pos.2 h1) gc; linarith
  · by_contra h0
    have xc' : c < x := by omega
    have gb : 0 < -cr (q 0) (q x) (q b) := by
      rw [← cr_swap']; exact hq.pos (by omega) (hbc.trans xc') hx
    have gc : 0 < -cr (q 0) (q x) (q c) := by
      rw [← cr_swap']; exact hq.pos (by omega) xc' hx
    have ga : 0 ≤ -cr (q 0) (q x) (q a) := by
      rcases Nat.eq_zero_or_pos a with rfl | a0
      · rw [cr_self', neg_zero]
      · rw [← cr_swap']; exact (hq.pos a0 (hab.trans (hbc.trans xc')) hx).le
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := mul_nonneg h2.le ga; have := mul_pos h3 gb; have := mul_pos h1 gc; linarith
    · have := mul_nonneg (neg_pos.2 h2).le ga; have := mul_pos (neg_pos.2 h3) gb
      have := mul_pos (neg_pos.2 h1) gc; linarith

theorem cr_add (a b c p : Plane) : cr a b p + cr b c p + cr c a p = cr a b c := by
  unfold cr; ring

/-- If a set lies on one side of a line, then so does its convex hull. -/
theorem hull_side (u w : Plane) {S : Set Plane} (h : ∀ x ∈ S, 0 ≤ cr u w x) {p : Plane}
    (hp : p ∈ convexHull ℝ S) : 0 ≤ cr u w p := by
  have hconv : Convex ℝ {x | 0 ≤ cr u w x} := by
    intro x hx y hy a b ha hb hab
    have e : cr u w (a • x + b • y) = a * cr u w x + b * cr u w y := by
      obtain rfl : a = 1 - b := by linarith
      simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    change 0 ≤ cr u w (a • x + b • y)
    rw [e]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min (t := {x | 0 ≤ cr u w x}) h hconv hp

theorem cr_ne_zero {Q : Finset Plane} (hQ : GeneralPosition Q) {a b c : Plane} (ha : a ∈ Q)
    (hb : b ∈ Q) (hc : c ∈ Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : cr a b c ≠ 0 :=
  fun h => hQ a ha b hb c hc hab hac hbc (collinear_of_det_eq_zero hab.symm h)

/-! ### Numbering the points -/

/-- The points of every set in general position can be numbered as in `Conf`. -/
theorem exists_conf {Q : Finset Plane} (hQ : GeneralPosition Q) (hne : Q.Nonempty) :
    ∃ q : ℕ → Plane, Conf Q.card q ∧ (∀ i < Q.card, q i ∈ Q) ∧ (∀ p ∈ Q, ∃ i < Q.card, q i = p) ∧
      ∀ i < Q.card, ∀ j < Q.card, q i = q j → i = j := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Q.card = n + 1 := ⟨Q.card - 1, by have := hne.card_pos; omega⟩
  rw [hn]
  obtain ⟨p, hp, hpmin⟩ := Q.exists_min_image (fun x => toLex (x 0, x 1)) hne
  have hbefore : ∀ r ∈ Q, r ≠ p → Before p r := by
    intro r hr hrp
    rcases Prod.Lex.le_iff.1 (hpmin r hr) with h | ⟨h, h'⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, lt_of_le_of_ne h' fun h'' => hrp (PiLp.ext fun i => ?_)⟩
      fin_cases i
      · exact h.symm
      · exact h''.symm
  have h9 : (Q.erase p).card = n := by rw [Finset.card_erase_of_mem hp, hn, Nat.add_sub_cancel]
  let e := (Q.erase p).equivFinOfCardEq h9
  let f : Fin n → WithTop ℝ := fun i => slopeTop p (e.symm i)
  let g : Fin n → Plane := fun i => (e.symm (Tuple.sort f i) : Plane)
  have hg : Monotone fun i => slopeTop p (g i) := Tuple.monotone_sort f
  have hgi : Function.Injective g := fun i j h =>
    (Tuple.sort f).injective (e.symm.injective (Subtype.ext h))
  have hgm : ∀ i, g i ≠ p ∧ g i ∈ Q := fun i => Finset.mem_erase.1 (e.symm (Tuple.sort f i)).2
  have hgs : ∀ x ∈ Q, x ≠ p → ∃ i, g i = x := fun x hx hxp =>
    ⟨(Tuple.sort f).symm (e ⟨x, Finset.mem_erase.2 ⟨hxp, hx⟩⟩), by simp [g]⟩
  let q : ℕ → Plane := fun k => if h : 0 < k ∧ k < n + 1 then g ⟨k - 1, by omega⟩ else p
  have q0 : q 0 = p := by simp [q]
  have qs : ∀ {k : ℕ} (h0 : 0 < k) (h : k < n + 1), q k = g ⟨k - 1, by omega⟩ := fun h0 h =>
    dite_eq_left ⟨h0, h⟩
  have hm : ∀ i < n + 1, q i ∈ Q := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [q0]; exact hp
    · rw [qs h0 hi]; exact (hgm _).2
  have hinj : ∀ i < n + 1, ∀ j < n + 1, q i = q j → i = j := by
    intro i hi j hj h
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · rw [q0, qs hj0 hj] at h; exact absurd h.symm (hgm _).1
    · rw [q0, qs hi0 hi] at h; exact absurd h (hgm _).1
    · rw [qs hi0 hi, qs hj0 hj] at h
      have := Fin.mk.inj_iff.1 (hgi h)
      omega
  refine ⟨q, ⟨?_, ?_, ?_⟩, hm, ?_, hinj⟩
  · intro a b c ha hb hc hab hac hbc
    exact cr_ne_zero hQ (hm a ha) (hm b hb) (hm c hc) (fun h => hab (hinj a ha b hb h))
      (fun h => hac (hinj a ha c hc h)) (fun h => hbc (hinj b hb c hc h))
  · intro i j hi hij hj
    rw [q0, qs hi (hij.trans hj), qs (hi.trans hij) hj]
    refine det_pos_of_slope_le hQ hp (hgm _).2 (hgm _).2 (hgm _).1 (hgm _).1 (fun h => ?_)
      (hbefore _ (hgm _).2 (hgm _).1) (hbefore _ (hgm _).2 (hgm _).1) (hg ?_)
    · have := Fin.mk.inj_iff.1 (hgi h)
      omega
    · exact Fin.mk_le_mk.2 (by omega)
  · intro i hi hin
    rw [q0, qs hi hin]
    exact hbefore _ (hgm _).2 (hgm _).1
  · intro x hx
    by_cases hxp : x = p
    · exact ⟨0, by omega, by rw [q0, hxp]⟩
    · obtain ⟨i, hi⟩ := hgs x hx hxp
      exact ⟨i + 1, by omega, by rw [qs (by omega) (by omega)]; exact hi⟩

end Spread
