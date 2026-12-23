import Lax219221.HoleNumbers
import Lax219221.PerturbedGrid
import Lax219221.PointSets

/-!
# Orientations and convex hulls in the plane
-/

namespace Lax219221Proofs

open Lax219221.HoleNumbers (h)
open Lax219221.PerturbedGrid (cr)
open Lax219221.PointSets (Plane)
open Finset

theorem cr_rot (A B C : Plane) : cr B C A = cr A B C := by unfold cr; ring

theorem cr_swap (A B C : Plane) : cr B A C = -cr A B C := by unfold cr; ring

theorem cr_swap' (A B C : Plane) : cr A C B = -cr A B C := by unfold cr; ring

theorem plane_ext {A B : Plane} (h0 : A 0 = B 0) (h1 : A 1 = B 1) : A = B := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Collinear points have orientation `0`. -/
theorem cr_eq_zero {A B C : Plane} (h : Collinear ℝ ({A, B, C} : Set Plane)) : cr A B C = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A) (by simp)).1 h
  obtain ⟨r, hr⟩ := hv B (by simp)
  obtain ⟨s, hs⟩ := hv C (by simp)
  have e : ∀ (t : ℝ) (i : Fin 2), (t • v +ᵥ A) i = t * v i + A i := fun t i => by simp
  unfold cr
  rw [hr, hs]
  simp only [e]
  ring

/-- A point with positive orientation with respect to all sides of a triangle lies in it. -/
theorem mem_tri {A B C Q : Plane} (h1 : 0 < cr A B Q) (h2 : 0 < cr B C Q) (h3 : 0 < cr C A Q)
    {s : Set Plane} (hA : A ∈ s) (hB : B ∈ s) (hC : C ∈ s) : Q ∈ convexHull ℝ s := by
  have hS : 0 < cr A B Q + cr B C Q + cr C A Q := by linarith
  have key := (convex_convexHull ℝ s).sum_mem (t := univ) (w := ![cr B C Q / (cr A B Q + cr B C Q + cr C A Q),
      cr C A Q / (cr A B Q + cr B C Q + cr C A Q), cr A B Q / (cr A B Q + cr B C Q + cr C A Q)])
    (z := ![A, B, C]) (by
      intro i _; fin_cases i <;> simp <;> positivity) (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp; ring) (by
      intro i _; fin_cases i
      · exact subset_convexHull ℝ s hA
      · exact subset_convexHull ℝ s hB
      · exact subset_convexHull ℝ s hC)
  convert key using 1
  have e : cr A B Q + cr B C Q + cr C A Q = cr A B C := by unfold cr; ring
  apply plane_ext
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    unfold cr; ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    unfold cr; ring

/-- The point of the segment `A B` with a given coordinate `i`. -/
theorem seg_pt {s : Set Plane} {A B : Plane} (hA : A ∈ s) (hB : B ∈ s) (i j : Fin 2) {q : ℝ}
    (h1 : A i < q) (h2 : q < B i) : ∃ E ∈ convexHull ℝ s, E i = q ∧
      E j * (B i - A i) = A j * (B i - q) + B j * (q - A i) := by
  have h3 : 0 < B i - A i := by linarith
  refine ⟨((B i - q) / (B i - A i)) • A + ((q - A i) / (B i - A i)) • B,
    convex_convexHull ℝ s (subset_convexHull ℝ s hA) (subset_convexHull ℝ s hB)
      (div_nonneg (by linarith) h3.le) (div_nonneg (by linarith) h3.le) (by field_simp; ring), ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp

/-- A point which lies on different sides of two chords below and above it lies in the
convex hull. The indices `i ≠ j` say which coordinate is increasing. -/
theorem mem_chords {s : Set Plane} {A B C D Q : Plane} (hA : A ∈ s) (hB : B ∈ s) (hC : C ∈ s)
    (hD : D ∈ s) {i j : Fin 2} (hij : i ≠ j) (h1 : A i < Q i) (h2 : Q i < B i) (h3 : C i < Q i)
    (h4 : Q i < D i) (h5 : A j * (B i - Q i) + B j * (Q i - A i) < Q j * (B i - A i))
    (h6 : Q j * (D i - C i) < C j * (D i - Q i) + D j * (Q i - C i)) : Q ∈ convexHull ℝ s := by
  obtain ⟨E, hE, e1, e2⟩ := seg_pt hA hB i j h1 h2
  obtain ⟨F, hF, f1, f2⟩ := seg_pt hC hD i j h3 h4
  have g1 : E j < Q j := by
    rw [← e2] at h5; exact lt_of_mul_lt_mul_right h5 (by linarith)
  have g2 : Q j < F j := by
    rw [← f2] at h6; exact lt_of_mul_lt_mul_right h6 (by linarith)
  have g3 : 0 < F j - E j := by linarith
  have := convex_convexHull ℝ s hE hF (a := (F j - Q j) / (F j - E j))
    (b := (Q j - E j) / (F j - E j)) (div_nonneg (by linarith) g3.le)
    (div_nonneg (by linarith) g3.le) (by field_simp; ring)
  convert this using 1
  have k1 : Q i = (((F j - Q j) / (F j - E j)) • E + ((Q j - E j) / (F j - E j)) • F) i := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1, f1]; field_simp; ring
  have k2 : Q j = (((F j - Q j) / (F j - E j)) • E + ((Q j - E j) / (F j - E j)) • F) j := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  ext l
  by_cases hl : l = i
  · subst hl; exact k1
  · have : l = j := by omega
    subst this; exact k2

/-- The same in terms of orientations: `Q` lies to the left of `A B` and to the right of `C D`,
and the coordinate `c` increases from `A` to `Q` to `B` and from `C` to `Q` to `D`. -/
theorem mem_chords_cr {s : Set Plane} {A B C D Q : Plane} (hA : A ∈ s) (hB : B ∈ s) (hC : C ∈ s)
    (hD : D ∈ s) (c : Fin 2) (h1 : A c < Q c) (h2 : Q c < B c) (h3 : C c < Q c)
    (h4 : Q c < D c) (h5 : 0 < cr A B Q) (h6 : 0 < cr C Q D) : Q ∈ convexHull ℝ s := by
  unfold cr at h5 h6
  fin_cases c
  · exact mem_chords hA hB hC hD (i := 0) (j := 1) (by decide) h1 h2 h3 h4
      (by linarith) (by linarith)
  · exact mem_chords hC hD hA hB (i := 1) (j := 0) (by decide) h3 h4 h1 h2
      (by linarith) (by linarith)

end Lax219221Proofs
