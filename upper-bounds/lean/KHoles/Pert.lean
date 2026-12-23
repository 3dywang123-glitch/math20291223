import KHoles.Geo
import KHoles.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field

/-!
# The perturbed grid (Section 2 of the paper)

The grid has `K` columns and `L` rows. The point `(x, y)` is moved to
`(x - ε' F_τ'(y), y + ε F_τ(x))`, where `δ` is small, `ε` is small in terms of `δ`, and `ε'` is small
in terms of `ε`. The signatures `τ` and `τ'` are arbitrary. `Pert` collects the properties of the perturbed grid which are used later on.
-/

namespace KHoles

open Planar Finset Filter Topology

/-- Twice the signed area of a triangle of lattice points. -/
def o (A B C : ℤ × ℤ) : ℤ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- The grid with `K` columns and `L` rows. -/
def grid (K L : ℕ) : Finset (ℤ × ℤ) := Ico 0 (K : ℤ) ×ˢ Ico 0 (L : ℤ)

theorem mem_grid {K L : ℕ} {A : ℤ × ℤ} :
    A ∈ grid K L ↔ (0 ≤ A.1 ∧ A.1 < K) ∧ (0 ≤ A.2 ∧ A.2 < L) := by
  simp [grid, mem_product]

/-- What we need to know about the perturbed grid. -/
structure Pert (K L : ℕ) (τ τ' : Signature) (π : ℤ × ℤ → Plane) : Prop where
  pos : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, 0 < o A B C → 0 < cr (π A) (π B) (π C)
  above : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, o A B C = 0 → A.1 < B.1 → B.1 < C.1 →
    Above .F τ A.1 B.1 C.1 → 0 < cr (π A) (π C) (π B)
  below : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, o A B C = 0 → A.1 < B.1 → B.1 < C.1 →
    Below .F τ A.1 B.1 C.1 → 0 < cr (π A) (π B) (π C)
  above' : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, A.1 = B.1 → B.1 = C.1 → A.2 < B.2 →
    B.2 < C.2 → Above .F τ' A.2 B.2 C.2 → 0 < cr (π A) (π C) (π B)
  below' : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, A.1 = B.1 → B.1 = C.1 → A.2 < B.2 →
    B.2 < C.2 → Below .F τ' A.2 B.2 C.2 → 0 < cr (π A) (π B) (π C)
  mono : ∀ A ∈ grid K L, ∀ B ∈ grid K L, A.1 < B.1 → π A 0 < π B 0
  mono' : ∀ A ∈ grid K L, ∀ B ∈ grid K L, A.1 = B.1 → A.2 < B.2 → π A 1 < π B 1

/-- `P ε ε'` holds if `ε > 0` is small and `ε' > 0` is small in terms of `ε`. -/
def Ev (P : ℝ → ℝ → Prop) : Prop := ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ ε' in 𝓝[>] (0 : ℝ), P ε ε'

theorem Ev.and {P Q : ℝ → ℝ → Prop} (h : Ev P) (h' : Ev Q) : Ev fun a b => P a b ∧ Q a b := by
  unfold Ev at *
  filter_upwards [h, h'] with a h1 h2 using h1.and h2

theorem Ev.all {ι : Type*} {s : Finset ι} {P : ι → ℝ → ℝ → Prop} (h : ∀ i ∈ s, Ev (P i)) :
    Ev fun a b => ∀ i ∈ s, P i a b := by
  unfold Ev at *
  rw [← eventually_all_finset] at h
  filter_upwards [h] with a h1 using (eventually_all_finset s).2 h1

theorem Ev.imp {p : Prop} {P : ℝ → ℝ → Prop} (h : p → Ev P) : Ev fun a b => p → P a b := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simp [hp, Ev]

theorem ev_pos {p q : ℝ} (hp : 0 < p) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p + t * q := by
  have h : Tendsto (fun t : ℝ => p + t * q) (𝓝 0) (𝓝 (p + 0 * q)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
  rw [zero_mul, add_zero] at h
  exact (h.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds

/-- The perturbed points. -/
noncomputable def pert (τ τ' : Signature) (δ ε ε' : ℝ) (A : ℤ × ℤ) : Plane :=
  !₂[(A.1 : ℝ) - ε' * fn .F τ' δ A.2, (A.2 : ℝ) + ε * fn .F τ δ A.1]

theorem pert_zero (τ τ' : Signature) (δ ε ε' : ℝ) (A : ℤ × ℤ) :
    pert τ τ' δ ε ε' A 0 = (A.1 : ℝ) - ε' * fn .F τ' δ A.2 := by simp [pert]

theorem pert_one (τ τ' : Signature) (δ ε ε' : ℝ) (A : ℤ × ℤ) :
    pert τ τ' δ ε ε' A 1 = (A.2 : ℝ) + ε * fn .F τ δ A.1 := by simp [pert]

theorem cr_pert (τ τ' : Signature) (δ ε ε' : ℝ) (A B C : ℤ × ℤ) :
    cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) =
      ((o A B C : ℤ) : ℝ) + ε * (((B.1 : ℝ) - A.1) * (fn .F τ δ C.1 - fn .F τ δ A.1) -
          ((C.1 : ℝ) - A.1) * (fn .F τ δ B.1 - fn .F τ δ A.1)) +
        ε' * ((((B.2 : ℝ) - A.2) * (fn .F τ' δ C.2 - fn .F τ' δ A.2) -
          ((C.2 : ℝ) - A.2) * (fn .F τ' δ B.2 - fn .F τ' δ A.2)) +
          ε * ((fn .F τ δ B.1 - fn .F τ δ A.1) * (fn .F τ' δ C.2 - fn .F τ' δ A.2) -
            (fn .F τ' δ B.2 - fn .F τ' δ A.2) * (fn .F τ δ C.1 - fn .F τ δ A.1))) := by
  simp only [cr, pert_zero, pert_one, o]
  push_cast
  ring

/-- The sign of the first order term. -/
theorem first_order {τ : Signature} {δ : ℝ} {N : ℕ} (h0 : 0 < δ) (hδ : δ * (12 * (N : ℝ) + 2) ≤ 1)
    {i k j : ℤ} (hi : 0 ≤ i) (h1 : i < k) (h2 : k < j) (hj : j < N) :
    (Above .F τ i k j → 0 < -(((k : ℝ) - i) * (fn .F τ δ j - fn .F τ δ i) -
        ((j : ℝ) - i) * (fn .F τ δ k - fn .F τ δ i))) ∧
      (Below .F τ i k j → 0 < ((k : ℝ) - i) * (fn .F τ δ j - fn .F τ δ i) -
        ((j : ℝ) - i) * (fn .F τ δ k - fn .F τ δ i)) := by
  have e1 : (0 : ℝ) ≤ i := by exact_mod_cast hi
  have e2 : (j : ℝ) ≤ N := by exact_mod_cast hj.le
  obtain ⟨p, q⟩ := rAbove_iff (K := .F) (τ := τ) h1 h2 h0
    (le_trans (mul_le_mul_of_nonneg_left (by linarith) h0.le) hδ)
  constructor
  · intro h
    have := p.2 h
    unfold RAbove at this; linarith
  · intro h
    have := q.2 h
    unfold RBelow at this; linarith

/-- The perturbed grid exists, and the points are moved as little as we like. -/
theorem exists_pert_small (K L : ℕ) (τ τ' : Signature) {η : ℝ} (hη : 0 < η) :
    ∃ π : ℤ × ℤ → Plane, Pert K L τ τ' π ∧
      ∀ A ∈ grid K L, |π A 0 - A.1| < η ∧ |π A 1 - A.2| < η := by
  obtain ⟨δ, h0, hK, hL⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (12 * (K : ℝ) + 2) ≤ 1 ∧
      δ * (12 * (L : ℝ) + 2) ≤ 1 := by
    have p1 : (0 : ℝ) ≤ K := by positivity
    have p2 : (0 : ℝ) ≤ L := by positivity
    refine ⟨1 / (12 * ((K : ℝ) + L) + 2), by positivity, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
    · rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  -- the statements for a single triple or pair
  have t1 : ∀ A B C : ℤ × ℤ, 0 < o A B C → Ev fun ε ε' =>
      0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) := by
    intro A B C h
    simp only [Ev, cr_pert]
    have h' : (0 : ℝ) < ((o A B C : ℤ) : ℝ) := by exact_mod_cast h
    filter_upwards [ev_pos h'] with ε hε using ev_pos hε
  have t2 : ∀ A B C : ℤ × ℤ, o A B C = 0 → (0 < ((B.1 : ℝ) - A.1) * (fn .F τ δ C.1 - fn .F τ δ A.1) -
      ((C.1 : ℝ) - A.1) * (fn .F τ δ B.1 - fn .F τ δ A.1)) → Ev fun ε ε' =>
      0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) := by
    intro A B C h h'
    simp only [Ev, cr_pert, h, Int.cast_zero, zero_add]
    filter_upwards [self_mem_nhdsWithin] with ε hε using ev_pos (mul_pos hε h')
  have t3 : ∀ A B C : ℤ × ℤ, A.1 = B.1 → B.1 = C.1 →
      (0 < ((B.2 : ℝ) - A.2) * (fn .F τ' δ C.2 - fn .F τ' δ A.2) -
        ((C.2 : ℝ) - A.2) * (fn .F τ' δ B.2 - fn .F τ' δ A.2)) → Ev fun ε ε' =>
      0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) := by
    intro A B C h1 h2 h'
    have h : o A B C = 0 := by simp [o, ← h1, ← h2]
    simp only [Ev, cr_pert, h, ← h2, ← h1, Int.cast_zero, zero_add, sub_self, zero_mul, mul_zero,
      add_zero]
    filter_upwards with ε
    filter_upwards [self_mem_nhdsWithin] with ε' hε' using mul_pos hε' h'
  have t4 : ∀ A B : ℤ × ℤ, A.1 < B.1 → Ev fun ε ε' =>
      pert τ τ' δ ε ε' A 0 < pert τ τ' δ ε ε' B 0 := by
    intro A B h
    simp only [Ev, pert_zero]
    have h' : (0 : ℝ) < (B.1 : ℝ) - A.1 := by
      have : (A.1 : ℝ) < B.1 := by exact_mod_cast h
      linarith
    filter_upwards with ε
    filter_upwards [ev_pos (q := fn .F τ' δ A.2 - fn .F τ' δ B.2) h'] with ε' hε'
    linarith
  have t5 : ∀ A B : ℤ × ℤ, A.1 = B.1 → A.2 < B.2 → Ev fun ε ε' =>
      pert τ τ' δ ε ε' A 1 < pert τ τ' δ ε ε' B 1 := by
    intro A B h h'
    simp only [Ev, pert_one, h]
    have h' : (A.2 : ℝ) < B.2 := by exact_mod_cast h'
    filter_upwards with ε
    filter_upwards with ε'
    linarith
  -- the triples of the grid
  have b : ∀ A ∈ grid K L, (0 ≤ A.1 ∧ A.1 < K) ∧ (0 ≤ A.2 ∧ A.2 < L) := fun A hA => mem_grid.1 hA
  have s0 : ∀ A B C : ℤ × ℤ, o A B C = 0 → o A C B = 0 := fun A B C h => by
    unfold o at *; linarith
  have a1 := Ev.all (s := grid K L) fun A _ => Ev.all (s := grid K L) fun B _ =>
    Ev.all (s := grid K L) fun C _ => Ev.imp (t1 A B C)
  have a2 := Ev.all (s := grid K L) fun A hA => Ev.all (s := grid K L) fun B _ =>
    Ev.all (s := grid K L) fun C hC => Ev.imp fun h : o A B C = 0 => Ev.imp fun h1 : A.1 < B.1 =>
      Ev.imp fun h2 : B.1 < C.1 => Ev.imp fun h3 : Above .F τ A.1 B.1 C.1 =>
        t2 A C B (s0 _ _ _ h) (by
          have := (first_order h0 hK (b A hA).1.1 h1 h2 (b C hC).1.2).1 h3; linarith)
  have a3 := Ev.all (s := grid K L) fun A hA => Ev.all (s := grid K L) fun B _ =>
    Ev.all (s := grid K L) fun C hC => Ev.imp fun h : o A B C = 0 => Ev.imp fun h1 : A.1 < B.1 =>
      Ev.imp fun h2 : B.1 < C.1 => Ev.imp fun h3 : Below .F τ A.1 B.1 C.1 =>
        t2 A B C h ((first_order h0 hK (b A hA).1.1 h1 h2 (b C hC).1.2).2 h3)
  have a4 := Ev.all (s := grid K L) fun A hA => Ev.all (s := grid K L) fun B _ =>
    Ev.all (s := grid K L) fun C hC => Ev.imp fun h : A.1 = B.1 => Ev.imp fun h' : B.1 = C.1 =>
      Ev.imp fun h1 : A.2 < B.2 => Ev.imp fun h2 : B.2 < C.2 =>
        Ev.imp fun h3 : Above .F τ' A.2 B.2 C.2 => t3 A C B (h.trans h') h'.symm (by
          have := (first_order h0 hL (b A hA).2.1 h1 h2 (b C hC).2.2).1 h3; linarith)
  have a5 := Ev.all (s := grid K L) fun A hA => Ev.all (s := grid K L) fun B _ =>
    Ev.all (s := grid K L) fun C hC => Ev.imp fun h : A.1 = B.1 => Ev.imp fun h' : B.1 = C.1 =>
      Ev.imp fun h1 : A.2 < B.2 => Ev.imp fun h2 : B.2 < C.2 =>
        Ev.imp fun h3 : Below .F τ' A.2 B.2 C.2 => t3 A B C h h'
          ((first_order h0 hL (b A hA).2.1 h1 h2 (b C hC).2.2).2 h3)
  have a6 := Ev.all (s := grid K L) fun A _ => Ev.all (s := grid K L) fun B _ => Ev.imp (t4 A B)
  have a7 := Ev.all (s := grid K L) fun A _ => Ev.all (s := grid K L) fun B _ =>
    Ev.imp fun h : A.1 = B.1 => Ev.imp (t5 A B h)
  have t8 : ∀ A : ℤ × ℤ, Ev fun ε ε' =>
      |pert τ τ' δ ε ε' A 0 - A.1| < η ∧ |pert τ τ' δ ε ε' A 1 - A.2| < η := by
    intro A
    simp only [Ev, pert_zero, pert_one]
    filter_upwards [ev_pos (q := fn .F τ δ A.1) hη, ev_pos (q := -fn .F τ δ A.1) hη] with ε h1 h2
    filter_upwards [ev_pos (q := fn .F τ' δ A.2) hη, ev_pos (q := -fn .F τ' δ A.2) hη] with ε' h3 h4
    rw [abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have a8 := Ev.all (s := grid K L) fun A _ => t8 A
  obtain ⟨ε, hε⟩ := (a1.and (a2.and (a3.and (a4.and (a5.and (a6.and (a7.and a8))))))).exists
  obtain ⟨ε', c1, c2, c3, c4, c5, c6, c7, c8⟩ := hε.exists
  exact ⟨pert τ τ' δ ε ε', ⟨c1, c2, c3, c4, c5, c6, c7⟩, c8⟩

/-- The perturbed grid exists. -/
theorem exists_pert (K L : ℕ) (τ τ' : Signature) : ∃ π : ℤ × ℤ → Plane, Pert K L τ τ' π := by
  obtain ⟨π, h, -⟩ := exists_pert_small K L τ τ' one_pos
  exact ⟨π, h⟩

namespace Pert

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane}

/-- Different points of the grid remain different. -/
theorem inj (h : Pert K L τ τ' π) {A B : ℤ × ℤ} (hA : A ∈ grid K L) (hB : B ∈ grid K L)
    (hAB : π A = π B) : A = B := by
  rcases lt_trichotomy A.1 B.1 with h1 | h1 | h1
  · have := h.mono A hA B hB h1; rw [hAB] at this; exact absurd this (lt_irrefl _)
  · rcases lt_trichotomy A.2 B.2 with h2 | h2 | h2
    · have := h.mono' A hA B hB h1 h2; rw [hAB] at this; exact absurd this (lt_irrefl _)
    · exact Prod.ext h1 h2
    · have := h.mono' B hB A hA h1.symm h2; rw [hAB] at this; exact absurd this (lt_irrefl _)
  · have := h.mono B hB A hA h1; rw [hAB] at this; exact absurd this (lt_irrefl _)

/-- No three points are collinear. -/
theorem ne_zero (h : Pert K L τ τ' π) {A B C : ℤ × ℤ} (hA : A ∈ grid K L) (hB : B ∈ grid K L)
    (hC : C ∈ grid K L) (h1 : A ≠ B) (h2 : A ≠ C) (h3 : B ≠ C) : cr (π A) (π B) (π C) ≠ 0 := by
  -- three points in lexicographic order
  have key : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, o A B C = 0 →
      (A.1 < B.1 ∨ A.1 = B.1 ∧ A.2 < B.2) → (B.1 < C.1 ∨ B.1 = C.1 ∧ B.2 < C.2) →
      cr (π A) (π B) (π C) ≠ 0 := by
    intro A hA B hB C hC h0 h1 h2
    have e : ∀ x y : ℤ, 0 < x → x * y = 0 → y = 0 := fun x y hx hxy =>
      (mul_eq_zero.1 hxy).resolve_left hx.ne'
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · rcases above_or_below .F τ h1 h2 with h3 | h3
      · have := h.above A hA B hB C hC h0 h1 h2 h3
        rw [cr_swap'] at this; linarith
      · exact (h.below A hA B hB C hC h0 h1 h2 h3).ne'
    · have := e (B.1 - A.1) (C.2 - B.2) (by omega) (by unfold o at h0; rw [← h2] at h0; linarith)
      omega
    · have := e (B.2 - A.2) (C.1 - A.1) (by omega) (by
        unfold o at h0; rw [h1] at h0 ⊢; linarith)
      omega
    · rcases above_or_below .F τ' h1' h2' with h3 | h3
      · have := h.above' A hA B hB C hC h1 h2 h1' h2' h3
        rw [cr_swap'] at this; linarith
      · exact (h.below' A hA B hB C hC h1 h2 h1' h2' h3).ne'
  have tri : ∀ A B : ℤ × ℤ, A ≠ B → (A.1 < B.1 ∨ A.1 = B.1 ∧ A.2 < B.2) ∨
      (B.1 < A.1 ∨ B.1 = A.1 ∧ B.2 < A.2) := by
    intro A B hne
    by_contra hc
    apply hne
    apply Prod.ext <;> omega
  rcases lt_trichotomy (o A B C) 0 with h0 | h0 | h0
  · have := h.pos A hA C hC B hB (by unfold o at *; linarith)
    rw [cr_swap'] at this; linarith
  · have r1 : cr (π B) (π C) (π A) = cr (π A) (π B) (π C) := cr_rot _ _ _
    have r2 : cr (π C) (π A) (π B) = cr (π A) (π B) (π C) := by rw [← cr_rot, ← r1]
    have r3 : cr (π B) (π A) (π C) = -cr (π A) (π B) (π C) := cr_swap _ _ _
    have r4 : cr (π A) (π C) (π B) = -cr (π A) (π B) (π C) := cr_swap' _ _ _
    have r5 : cr (π C) (π B) (π A) = -cr (π A) (π B) (π C) := by rw [cr_swap, r1]
    have o1 : o B C A = 0 := by unfold o at *; linarith
    have o2 : o C A B = 0 := by unfold o at *; linarith
    have o3 : o B A C = 0 := by unfold o at *; linarith
    have o4 : o A C B = 0 := by unfold o at *; linarith
    have o5 : o C B A = 0 := by unfold o at *; linarith
    rcases tri A B h1 with a | a <;> rcases tri A C h2 with b | b <;> rcases tri B C h3 with c | c
    · exact key A hA B hB C hC h0 a c
    · have := key A hA C hC B hB o4 b c
      rw [r4] at this; exact neg_ne_zero.1 this
    · exfalso; omega
    · have := key C hC A hA B hB o2 b a
      rwa [r2] at this
    · have := key B hB A hA C hC o3 a b
      rw [r3] at this; exact neg_ne_zero.1 this
    · exfalso; omega
    · have := key B hB C hC A hA o1 c b
      rwa [r1] at this
    · have := key C hC B hB A hA o5 c a
      rw [r5] at this; exact neg_ne_zero.1 this
  · exact (h.pos A hA B hB C hC h0).ne'

/-- The set of the perturbed points. -/
theorem generalPosition (h : Pert K L τ τ' π) :
    GeneralPosition ((grid K L).image π) := by
  intro a ha b hb c hc h1 h2 h3 hcol
  obtain ⟨A, hA, rfl⟩ := mem_image.1 ha
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hb
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hc
  exact h.ne_zero hA hB hC (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
    (fun e => h3 (by rw [e])) (cr_eq_zero hcol)

end Pert

end KHoles
