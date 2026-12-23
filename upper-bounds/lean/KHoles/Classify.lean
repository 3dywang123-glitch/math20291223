import KHoles.Pert
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.GCD

/-!
# The three types of holes (Lemma 6 of the paper)

`Thin S` collects the properties of the set `S` of lattice points which belongs to a hole of a
perturbed grid. Such a set lies on two consecutive parallel lattice lines, or it consists of the
vertices of a lattice triangle of area `2` and of some midpoints of its sides.
-/

namespace KHoles

open Finset

/-- The determinant of two integer vectors. -/
def det (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

/-- The lattice point `A + c v + h w`. -/
def co (A v w : ℤ × ℤ) (c h : ℤ) : ℤ × ℤ := (A.1 + c * v.1 + h * w.1, A.2 + c * v.2 + h * w.2)

theorem co_zero (A v w : ℤ × ℤ) : co A v w 0 0 = A := by simp [co]

theorem o_co (A v w : ℤ × ℤ) (a b c d e f : ℤ) :
    o (co A v w a b) (co A v w c d) (co A v w e f) =
      ((c - a) * (f - b) - (d - b) * (e - a)) * det v w := by
  simp only [o, co, det]; ring

/-- Coordinates with respect to a basis of the lattice. -/
theorem exists_co (A : ℤ × ℤ) {v w : ℤ × ℤ} (h : det v w = 1) (z : ℤ × ℤ) :
    ∃ c h : ℤ, z = co A v w c h := by
  refine ⟨(z.1 - A.1) * w.2 - (z.2 - A.2) * w.1, v.1 * (z.2 - A.2) - v.2 * (z.1 - A.1), ?_⟩
  unfold det at h
  apply Prod.ext
  · simp only [co]; linear_combination (-(z.1 - A.1)) * h
  · simp only [co]; linear_combination (-(z.2 - A.2)) * h

/-- The lattice length of a segment. -/
def len (A B : ℤ × ℤ) : ℕ := Int.gcd (B.1 - A.1) (B.2 - A.2)

theorem len_co {A v w : ℤ × ℤ} (hd : det v w = 1) {a b c d k : ℤ} (hk : 0 < k)
    (h1 : k ∣ c - a) (h2 : k ∣ d - b) (hne : ¬(c = a ∧ d = b)) :
    k ≤ len (co A v w a b) (co A v w c d) := by
  have e1 : (co A v w c d).1 - (co A v w a b).1 = (c - a) * v.1 + (d - b) * w.1 := by
    simp only [co]; ring
  have e2 : (co A v w c d).2 - (co A v w a b).2 = (c - a) * v.2 + (d - b) * w.2 := by
    simp only [co]; ring
  have h3 : k ∣ (len (co A v w a b) (co A v w c d) : ℤ) := by
    unfold len
    rw [e1, e2]
    exact Int.dvd_coe_gcd (dvd_add (h1.mul_right _) (h2.mul_right _))
      (dvd_add (h1.mul_right _) (h2.mul_right _))
  refine Int.le_of_dvd ?_ h3
  have h4 : len (co A v w a b) (co A v w c d) ≠ 0 := by
    unfold len
    rw [e1, e2, Ne, Int.gcd_eq_zero_iff]
    rintro ⟨h5, h6⟩
    unfold det at hd
    apply hne
    constructor
    · have : c - a = ((c - a) * v.1 + (d - b) * w.1) * w.2 -
          ((c - a) * v.2 + (d - b) * w.2) * w.1 := by linear_combination (-(c - a)) * hd
      rw [h5, h6] at this; linarith
    · have : d - b = ((c - a) * v.2 + (d - b) * w.2) * v.1 -
          ((c - a) * v.1 + (d - b) * w.1) * v.2 := by linear_combination (-(d - b)) * hd
      rw [h5, h6] at this; linarith
  omega

/-- `q` is a lattice point strictly between `A` and `B`. -/
def Btw (A B q : ℤ × ℤ) : Prop :=
  ∃ v w : ℤ × ℤ, det v w = 1 ∧ ∃ i s : ℤ, 0 < i ∧ i < s ∧ q = co A v w i 0 ∧ B = co A v w s 0

/-- The properties of the holes which are used for the classification. -/
structure Thin (S : Finset (ℤ × ℤ)) : Prop where
  tri : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ∀ q : ℤ × ℤ, 0 < o A B q → 0 < o B C q → 0 < o C A q → False
  side : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ∀ D ∈ S, ∀ q, Btw A B q → 0 < o A B C → 0 < o B A D → False

/-- `S` lies on two consecutive parallel lattice lines. -/
def TwoLines (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ A v w : ℤ × ℤ, det v w = 1 ∧ ∀ z ∈ S, ∃ i h : ℤ, (h = 0 ∨ h = 1) ∧ z = co A v w i h

/-- `S` consists of the vertices of a triangle and of midpoints of its sides. -/
def ThreeLines (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ A v w : ℤ × ℤ, det v w = 1 ∧ co A v w 0 0 ∈ S ∧ co A v w 2 0 ∈ S ∧ co A v w 0 2 ∈ S ∧
    ∀ z ∈ S, ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ 2 ∧ z = co A v w i j

variable {S : Finset (ℤ × ℤ)}

/-- The points at height `h ≥ 2` over a segment of maximal lattice length. -/
theorem height_two (hS : Thin S) {A v w : ℤ × ℤ} (hd : det v w = 1) {s : ℤ} (hs : 1 ≤ s)
    (hmax : ∀ a b c d : ℤ, co A v w a b ∈ S → co A v w c d ∈ S →
      (len (co A v w a b) (co A v w c d) : ℤ) ≤ s)
    (hA : co A v w 0 0 ∈ S) (hB : co A v w s 0 ∈ S) {c h : ℤ} (hC : co A v w c h ∈ S)
    (hh : 2 ≤ h) : s = 2 ∧ h = 2 ∧ c % 2 = 0 := by
  have e1 := Int.emod_add_mul_ediv c h
  have e2 := Int.emod_nonneg c (show h ≠ 0 by omega)
  have e3 := Int.emod_lt_of_pos c (show 0 < h by omega)
  have key : (h - 1) * (s - 1) + c % h ≤ 1 := by
    by_contra hc
    refine hS.tri _ hA _ hB _ hC (co A v w (c / h + 1) 1) ?_ ?_ ?_
    · rw [o_co, hd]; linarith
    · rw [o_co, hd]; nlinarith
    · rw [o_co, hd]; nlinarith
  rcases (by omega : s = 1 ∨ 2 ≤ s) with rfl | hs2
  · exfalso
    rcases (by omega : c % h = 0 ∨ c % h = 1) with hr | hr
    · have := len_co (A := A) hd (a := 0) (b := 0) (c := c) (d := h) (k := h) (by omega)
        (by simpa using Int.dvd_of_emod_eq_zero hr) (by simp) (by omega)
      have := hmax _ _ _ _ hA hC
      omega
    · have := len_co (A := A) hd (a := 1) (b := 0) (c := c) (d := h) (k := h) (by omega)
        (by rw [hr] at e1; exact ⟨c / h, by linarith⟩) (by simp) (by omega)
      have := hmax _ _ _ _ hB hC
      omega
  · have h4 : 1 ≤ (h - 1) * (s - 1) := by nlinarith
    have h5 : (h - 1) * (s - 1) = 1 := by omega
    have h6 : h = 2 := by nlinarith
    subst h6
    exact ⟨by linarith, rfl, by omega⟩

/-- The case that some side contains a lattice point in its interior. -/
theorem classify_long (hS : Thin S) {A v w : ℤ × ℤ} (hd : det v w = 1) {s : ℤ} (hs : 2 ≤ s)
    (hmax : ∀ a b c d : ℤ, co A v w a b ∈ S → co A v w c d ∈ S →
      (len (co A v w a b) (co A v w c d) : ℤ) ≤ s)
    (hA : co A v w 0 0 ∈ S) (hB : co A v w s 0 ∈ S)
    (hpos : ∀ c h : ℤ, co A v w c h ∈ S → 0 ≤ h) : TwoLines S ∨ ThreeLines S := by
  by_cases h1 : ∀ c h : ℤ, co A v w c h ∈ S → h ≤ 1
  · left
    refine ⟨A, v, w, hd, fun z hz => ?_⟩
    obtain ⟨c, h, rfl⟩ := exists_co A hd z
    have := hpos c h hz
    have := h1 c h hz
    exact ⟨c, h, by omega, rfl⟩
  · right
    push Not at h1
    obtain ⟨c, h, hC, hh⟩ := h1
    obtain ⟨rfl, rfl, hc⟩ := height_two hS hd (by omega) hmax hA hB hC (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, c = 2 * m := ⟨c / 2, by omega⟩
    -- the new second basis vector
    let u : ℤ × ℤ := (m * v.1 + w.1, m * v.2 + w.2)
    have hu : det v u = 1 := by rw [← hd]; simp only [det, u]; ring
    have cu : ∀ i j, co A v u i j = co A v w (i + m * j) j := fun i j => by
      apply Prod.ext <;> simp only [co, u] <;> ring
    have hA' : co A v u 0 0 ∈ S := by rw [cu]; simpa using hA
    have hB' : co A v u 2 0 ∈ S := by rw [cu]; simpa using hB
    have hC' : co A v u 0 2 ∈ S := by rw [cu, zero_add, mul_comm]; exact hC
    refine ⟨A, v, u, hu, hA', hB', hC', fun z hz => ?_⟩
    obtain ⟨i, j, rfl⟩ := exists_co A hu z
    refine ⟨i, j, ?_, ?_, ?_, rfl⟩
    · by_contra hi
      -- the side from `A` to `A + 2 u`
      refine hS.side _ hC' _ hA' _ hB' _ hz (co A v u 0 1) ⟨(-u.1, -u.2), v, ?_, 1, 2, by norm_num,
        by norm_num, ?_, ?_⟩ ?_ ?_
      · rw [← hu]; simp only [det]; ring
      · apply Prod.ext <;> simp only [co] <;> ring
      · apply Prod.ext <;> simp only [co] <;> ring
      · rw [o_co, hu]; norm_num
      · rw [o_co, hu]; linarith
    · rw [cu] at hz; exact hpos _ _ hz
    · by_contra hj
      -- the side from `A + 2 v` to `A + 2 u`
      refine hS.side _ hB' _ hC' _ hA' _ hz (co A v u 1 1) ⟨(u.1 - v.1, u.2 - v.2), (-v.1, -v.2), ?_,
        1, 2, by norm_num, by norm_num, ?_, ?_⟩ ?_ ?_
      · rw [← hu]; simp only [det]; ring
      · apply Prod.ext <;> simp only [co] <;> ring
      · apply Prod.ext <;> simp only [co] <;> ring
      · rw [o_co, hu]; norm_num
      · rw [o_co, hu]; linarith

/-- The case that all sides are primitive. -/
theorem classify_short (hS : Thin S) {A v w : ℤ × ℤ} (hd : det v w = 1)
    (hmax : ∀ a b c d : ℤ, co A v w a b ∈ S → co A v w c d ∈ S →
      (len (co A v w a b) (co A v w c d) : ℤ) ≤ 1)
    (hA : co A v w 0 0 ∈ S) (hB : co A v w 1 0 ∈ S)
    (hb : ∀ c h : ℤ, co A v w c h ∈ S → -1 ≤ h ∧ h ≤ 1) : TwoLines S := by
  by_cases h1 : ∀ c h : ℤ, co A v w c h ∈ S → 0 ≤ h
  · refine ⟨A, v, w, hd, fun z hz => ?_⟩
    obtain ⟨c, h, rfl⟩ := exists_co A hd z
    have := hb c h hz
    have := h1 c h hz
    exact ⟨c, h, by omega, rfl⟩
  by_cases h2 : ∀ c h : ℤ, co A v w c h ∈ S → h ≤ 0
  · refine ⟨A, (-v.1, -v.2), (-w.1, -w.2), by rw [← hd]; simp only [det]; ring, fun z hz => ?_⟩
    obtain ⟨c, h, rfl⟩ := exists_co A hd z
    have := hb c h hz
    have := h2 c h hz
    exact ⟨-c, -h, by omega, by apply Prod.ext <;> simp only [co] <;> ring⟩
  push Not at h1 h2
  obtain ⟨d, h, hD, hh⟩ := h1
  obtain rfl : h = -1 := by have := hb d h hD; omega
  obtain ⟨c, h, hC, hh⟩ := h2
  obtain rfl : h = 1 := by have := hb c h hC; omega
  -- the diagonals of the quadrangle intersect in the middle of the first one
  have key : ∀ c d : ℤ, co A v w c 1 ∈ S → co A v w d (-1) ∈ S → c + d = 1 := by
    intro c d hC hD
    have hodd : (c - d) % 2 ≠ 0 := by
      intro h0
      have := len_co (A := A) hd (a := d) (b := -1) (c := c) (d := 1) (k := 2) (by omega)
        (Int.dvd_of_emod_eq_zero h0) (by norm_num) (by omega)
      have := hmax _ _ _ _ hD hC
      omega
    rcases (by omega : c + d = 1 ∨ 3 ≤ c + d ∨ c + d ≤ -1) with h0 | h0 | h0
    · exact h0
    · exfalso
      refine hS.tri _ hA _ hD _ hC (co A v w 1 0) ?_ ?_ ?_ <;> rw [o_co, hd] <;> linarith
    · exfalso
      refine hS.tri _ hB _ hC _ hD (co A v w 0 0) ?_ ?_ ?_ <;> rw [o_co, hd] <;> linarith
  have hcd := key c d hC hD
  obtain rfl : d = 1 - c := by omega
  refine ⟨co A v w 1 0, (c * v.1 + w.1, c * v.2 + w.2), (-v.1, -v.2), ?_, fun z hz => ?_⟩
  · rw [← hd]; simp only [det]; ring
  obtain ⟨i, j, rfl⟩ := exists_co A hd z
  obtain ⟨j1, j2⟩ := hb i j hz
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = -1) with rfl | rfl | rfl
  · have hi : i = 0 ∨ i = 1 := by
      by_contra hc
      have a1 := len_co (A := A) hd (a := 0) (b := 0) (c := i) (d := 0) (k := |i|)
        (abs_pos.2 (by omega)) (by simp) (by simp) (by omega)
      have a2 := hmax _ _ _ _ hA hz
      have a3 := len_co (A := A) hd (a := 1) (b := 0) (c := i) (d := 0) (k := |i - 1|)
        (abs_pos.2 (by omega)) (by simp) (by simp) (by omega)
      have a4 := hmax _ _ _ _ hB hz
      have a5 := abs_le.1 (a1.trans a2)
      have a6 := abs_le.1 (a3.trans a4)
      omega
    rcases hi with rfl | rfl
    · exact ⟨0, 1, Or.inr rfl, by apply Prod.ext <;> simp only [co] <;> ring⟩
    · exact ⟨0, 0, Or.inl rfl, by apply Prod.ext <;> simp only [co] <;> ring⟩
  · obtain rfl : i = c := by have := key i (1 - c) hz hD; omega
    exact ⟨1, 1, Or.inr rfl, by apply Prod.ext <;> simp only [co] <;> ring⟩
  · obtain rfl : i = 1 - c := by have := key c i hC hz; omega
    exact ⟨-1, 0, Or.inl rfl, by apply Prod.ext <;> simp only [co] <;> ring⟩

/-- **Lemma 6.** -/
theorem classify (hS : Thin S) (h2 : 2 ≤ S.card) : TwoLines S ∨ ThreeLines S := by
  -- a pair of maximal lattice length
  have hne : S.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < S.card by omega)
    exact ⟨(a, b), mem_offDiag.2 ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨A, B⟩, hAB, hmax⟩ := exists_max_image S.offDiag (fun x => len x.1 x.2) hne
  obtain ⟨hA, hB, hABne⟩ := mem_offDiag.1 hAB
  dsimp only at hA hB hABne
  have hmax' : ∀ x ∈ S, ∀ y ∈ S, len x y ≤ len A B := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp [len]
    · exact hmax (x, y) (mem_offDiag.2 ⟨hx, hy, hxy⟩)
  have hs : 1 ≤ len A B := by
    rw [Nat.one_le_iff_ne_zero]
    unfold len
    rw [Ne, Int.gcd_eq_zero_iff]
    rintro ⟨h3, h4⟩
    exact hABne (Prod.ext (by omega) (by omega))
  obtain ⟨v1, hv1⟩ : ((len A B : ℕ) : ℤ) ∣ B.1 - A.1 := Int.gcd_dvd_left ..
  obtain ⟨v2, hv2⟩ : ((len A B : ℕ) : ℤ) ∣ B.2 - A.2 := Int.gcd_dvd_right ..
  have hbez := Int.gcd_eq_gcd_ab (B.1 - A.1) (B.2 - A.2)
  set x := Int.gcdA (B.1 - A.1) (B.2 - A.2)
  set y := Int.gcdB (B.1 - A.1) (B.2 - A.2)
  change ((len A B : ℕ) : ℤ) = _ at hbez
  generalize len A B = s at *
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs
  have hd : det (v1, v2) (-y, x) = 1 := by
    simp only [det]
    have : (s : ℤ) * (v1 * x - v2 * -y) = s * 1 := by
      rw [hv1, hv2] at hbez; linear_combination -hbez
    exact mul_left_cancel₀ hs0.ne' this
  have eA : co A (v1, v2) (-y, x) 0 0 = A := co_zero _ _ _
  have eB : co A (v1, v2) (-y, x) s 0 = B := by
    apply Prod.ext <;> simp only [co] <;> linarith
  have hA' : co A (v1, v2) (-y, x) 0 0 ∈ S := by rw [eA]; exact hA
  have hB' : co A (v1, v2) (-y, x) s 0 ∈ S := by rw [eB]; exact hB
  generalize ((v1, v2) : ℤ × ℤ) = v at *
  generalize ((-y, x) : ℤ × ℤ) = w at *
  have hm : ∀ a b c d : ℤ, co A v w a b ∈ S → co A v w c d ∈ S →
      (len (co A v w a b) (co A v w c d) : ℤ) ≤ s := fun a b c d h h' => by
    exact_mod_cast hmax' _ h _ h'
  -- the same segment from the other side
  have cv : ∀ i j, co B (-v.1, -v.2) (-w.1, -w.2) i j = co A v w (s - i) (-j) := fun i j => by
    rw [← eB]; apply Prod.ext <;> simp only [co] <;> ring
  have hd' : det (-v.1, -v.2) (-w.1, -w.2) = 1 := by rw [← hd]; simp only [det]; ring
  have hA'' : co B (-v.1, -v.2) (-w.1, -w.2) 0 0 ∈ S := by rw [cv]; simpa using hB'
  have hB'' : co B (-v.1, -v.2) (-w.1, -w.2) s 0 ∈ S := by rw [cv]; simpa using hA'
  have hm' : ∀ a b c d : ℤ, co B (-v.1, -v.2) (-w.1, -w.2) a b ∈ S →
      co B (-v.1, -v.2) (-w.1, -w.2) c d ∈ S →
      (len (co B (-v.1, -v.2) (-w.1, -w.2) a b) (co B (-v.1, -v.2) (-w.1, -w.2) c d) : ℤ) ≤ s :=
    fun a b c d h h' => by exact_mod_cast hmax' _ h _ h'
  rcases (by omega : s = 1 ∨ 2 ≤ s) with rfl | hs2
  · left
    refine classify_short hS hd (by exact_mod_cast hm) hA' (by exact_mod_cast hB') fun c h hC => ?_
    constructor
    · by_contra hh
      have h3 : co B (-v.1, -v.2) (-w.1, -w.2) (1 - c) (-h) ∈ S := by rw [cv]; simpa using hC
      have := height_two hS hd' (by omega) hm' hA'' hB'' h3 (by omega)
      omega
    · by_contra hh
      have := height_two hS hd (by omega) hm hA' hB' hC (by omega)
      omega
  · -- all points lie on one side
    have hs2' : (2 : ℤ) ≤ s := by exact_mod_cast hs2
    by_cases hpos : ∀ c h : ℤ, co A v w c h ∈ S → 0 ≤ h
    · exact classify_long hS hd hs2' hm hA' hB' hpos
    · refine classify_long hS hd' hs2' hm' hA'' hB'' fun c h hC => ?_
      by_contra hh
      push Not at hpos
      obtain ⟨c', h', hD, hh'⟩ := hpos
      rw [cv] at hC
      refine hS.side _ hA' _ hB' _ hC _ hD (co A v w 1 0) ⟨v, w, hd, 1, s, by norm_num, by omega,
        by rw [co_zero], by rw [co_zero]⟩ ?_ ?_
      · rw [o_co, hd]; nlinarith
      · rw [o_co, hd]; nlinarith

end KHoles
