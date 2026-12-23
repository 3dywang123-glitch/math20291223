import Lax363997.RandomDirections
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# The average over all directions

For the direction `(cos φ, sin φ)` the projection of a point `x` is `proj φ x`. We show that the average
over all `φ` of `(1 - |proj φ p - proj φ q| / w)₊` is at most `(π / 8) * (w / |pq|)`.
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.RandomDirections Real

/-- The weight function `f(x) = (1 - x / w)₊`. -/
noncomputable def weight (w x : ℝ) : ℝ := max (1 - x / w) 0

lemma weight_nonneg (w x : ℝ) : 0 ≤ weight w x := le_max_right _ _

lemma le_weight (w x : ℝ) : 1 - x / w ≤ weight w x := le_max_left _ _

lemma weight_anti {w : ℝ} (hw : 0 < w) {x y : ℝ} (hxy : x ≤ y) : weight w y ≤ weight w x := by
  unfold weight
  have : x / w ≤ y / w := div_le_div_of_nonneg_right hxy hw.le
  exact max_le_max (by linarith) le_rfl

lemma continuous_weight (w : ℝ) : Continuous (weight w) := by
  unfold weight
  fun_prop

/-- Concavity of the sine: `t * sin x ≤ sin (t * x)` for `t ∈ [0, 1]` and `x ∈ [0, π]`. -/
lemma mul_sin_le_sin_mul {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ π) :
    t * sin x ≤ sin (t * x) := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (x := x) ⟨hx0, hx1⟩ (y := 0)
    ⟨le_rfl, pi_pos.le⟩ ht0 (sub_nonneg.2 ht1) (by ring)
  simpa using h

/-- The integral of the weight over a quarter of the circle. -/
lemma integral_weight_sin_le {t : ℝ} (ht : 0 < t) :
    ∫ ψ in (0 : ℝ)..(π / 2), weight t (sin ψ) ≤ π ^ 2 / 16 * t := by
  have hcont : Continuous fun ψ => weight t (sin ψ) :=
    (continuous_weight t).comp continuous_sin
  rcases le_total 1 t with h1 | h1
  · -- If `t ≥ 1`, the integral is equal to `π / 2 - 1 / t`.
    have h : ∀ ψ, weight t (sin ψ) = 1 - sin ψ / t := fun ψ => by
      refine max_eq_left ?_
      have := sin_le_one ψ
      rw [sub_nonneg, div_le_one ht]
      linarith
    have hint : ∫ ψ in (0 : ℝ)..(π / 2), weight t (sin ψ) = π / 2 - 1 / t := by
      simp only [h]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_sin.div_const t).intervalIntegrable _ _), intervalIntegral.integral_div,
        integral_sin]
      simp
    have h3 : π ^ 2 / 16 * t - (π / 2 - 1 / t) = (π * t / 4 - 1) ^ 2 / t := by
      field_simp
      ring
    have h2 : 0 ≤ (π * t / 4 - 1) ^ 2 / t := by positivity
    rw [hint]
    linarith
  · -- If `t ≤ 1`, the integral is at most `t * (π / 2 - 1)`.
    have hπ := pi_pos
    have ht0 : 0 ≤ t * (π / 2) := by positivity
    have htπ : t * (π / 2) ≤ π / 2 := by nlinarith
    have hA : ∫ ψ in (0 : ℝ)..(t * (π / 2)), weight t (sin ψ) ≤
        ∫ ψ in (0 : ℝ)..(t * (π / 2)), (1 - sin (ψ / t)) := by
      refine intervalIntegral.integral_mono_on ht0 (hcont.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro ψ hψ
      have hx0 : 0 ≤ ψ / t := div_nonneg hψ.1 ht.le
      have hx1 : ψ / t ≤ π / 2 := by
        rw [div_le_iff₀ ht]
        linarith [hψ.2]
      have h := mul_sin_le_sin_mul ht.le h1 hx0 (hx1.trans (by linarith))
      have hψt : t * (ψ / t) = ψ := by field_simp
      rw [hψt] at h
      refine max_le ?_ (by linarith [sin_le_one (ψ / t)])
      have : sin (ψ / t) ≤ sin ψ / t := by
        rw [le_div_iff₀ ht]
        linarith
      linarith
    have hA' : ∫ ψ in (0 : ℝ)..(t * (π / 2)), (1 - sin (ψ / t)) = t * (π / 2 - 1) := by
      rw [intervalIntegral.integral_comp_div (fun x => 1 - sin x) ht.ne', zero_div,
        mul_div_cancel_left₀ _ ht.ne', smul_eq_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_sin.intervalIntegrable _ _), integral_sin]
      simp
    have hB : ∫ ψ in (t * (π / 2))..(π / 2), weight t (sin ψ) = 0 := by
      have h0 : ∀ ψ ∈ Set.uIcc (t * (π / 2)) (π / 2), weight t (sin ψ) = (fun _ => (0 : ℝ)) ψ := by
        intro ψ hψ
        rw [Set.uIcc_of_le htπ] at hψ
        have h2 : t ≤ sin ψ := by
          have h3 : 2 / π * (t * (π / 2)) ≤ 2 / π * ψ :=
            mul_le_mul_of_nonneg_left hψ.1 (by positivity)
          have h4 : 2 / π * (t * (π / 2)) = t := by field_simp
          have h5 := Real.mul_le_sin (ht0.trans hψ.1) hψ.2
          linarith
        refine max_eq_right ?_
        rw [sub_nonpos, one_le_div ht]
        exact h2
      rw [intervalIntegral.integral_congr h0]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (t * (π / 2))) (hcont.intervalIntegrable (t * (π / 2)) (π / 2)),
      hB, add_zero]
    refine hA.trans ?_
    rw [hA']
    nlinarith [mul_nonneg ht.le (sq_nonneg (π / 4 - 1))]

/-- The integral of the weight over half of the circle. -/
lemma integral_weight_abs_sin_le {t : ℝ} (ht : 0 < t) :
    ∫ ψ in (0 : ℝ)..π, weight t |sin ψ| ≤ π ^ 2 / 8 * t := by
  have hcont : Continuous fun ψ => weight t |sin ψ| :=
    (continuous_weight t).comp continuous_sin.abs
  have h1 : ∫ ψ in (0 : ℝ)..(π / 2), weight t |sin ψ| =
      ∫ ψ in (0 : ℝ)..(π / 2), weight t (sin ψ) := by
    refine intervalIntegral.integral_congr ?_
    intro ψ hψ
    rw [Set.uIcc_of_le (by positivity)] at hψ
    have : 0 ≤ sin ψ :=
      sin_nonneg_of_nonneg_of_le_pi hψ.1 (hψ.2.trans (by linarith [pi_pos]))
    simp only [abs_of_nonneg this]
  have h2 : ∫ ψ in (π / 2)..π, weight t |sin ψ| =
      ∫ ψ in (0 : ℝ)..(π / 2), weight t |sin ψ| := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun ψ => weight t |sin ψ|) π
    simp only [sin_pi_sub, sub_zero] at h
    rw [h]
    congr 1
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (π / 2))
    (hcont.intervalIntegrable (π / 2) π), h2, h1]
  linarith [integral_weight_sin_le ht]

/-- The projection of the point `x` to the direction `(cos φ, sin φ)`. -/
noncomputable def proj (φ : ℝ) (x : Plane) : ℝ := x 0 * cos φ + x 1 * sin φ



lemma continuous_proj (x : Plane) : Continuous fun φ => proj φ x := by
  unfold proj
  fun_prop

lemma dist_eq_sqrt (p q : Plane) : dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Polar coordinates for the vector `p - q`. -/
lemma exists_angle (p q : Plane) :
    ∃ β : ℝ, ∀ φ, proj φ p - proj φ q = dist p q * sin (β - φ) := by
  refine ⟨Complex.arg ⟨-(p 1 - q 1), p 0 - q 0⟩, fun φ => ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨-(p 1 - q 1), p 0 - q 0⟩
  have h2 := Complex.norm_mul_sin_arg ⟨-(p 1 - q 1), p 0 - q 0⟩
  have hn : ‖(⟨-(p 1 - q 1), p 0 - q 0⟩ : ℂ)‖ = dist p q := by
    rw [dist_eq_sqrt, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    ring
  rw [hn] at h1 h2
  simp only at h1 h2
  rw [sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, h1, h2]
  unfold proj
  ring



/-- Lemma 6 for the directions in a half circle. This is enough, because `u` and `-u` give the
same projections. -/
lemma integral_weight_half_circle_le {p q : Plane} (hpq : p ≠ q) {w : ℝ} (hw : 0 < w) :
    ∫ φ in (0 : ℝ)..π, weight w |proj φ p - proj φ q| ≤ π * (π / 8 * (w / dist p q)) := by
  have hd : 0 < dist p q := dist_pos.2 hpq
  obtain ⟨β, hβ⟩ := exists_angle p q
  have h1 : ∀ φ, weight w |proj φ p - proj φ q| =
      (fun ψ => weight (w / dist p q) |sin ψ|) (β - φ) := by
    intro φ
    rw [hβ, abs_mul, abs_of_pos hd]
    unfold weight
    congr 2
    field_simp
  have hper : Function.Periodic (fun ψ => weight (w / dist p q) |sin ψ|) π := by
    intro ψ
    simp only [sin_add_pi, abs_neg]
  have h2 : ∫ φ in (0 : ℝ)..π, weight w |proj φ p - proj φ q| =
      ∫ ψ in (0 : ℝ)..π, weight (w / dist p q) |sin ψ| := by
    simp only [h1]
    rw [intervalIntegral.integral_comp_sub_left (fun ψ => weight (w / dist p q) |sin ψ|) β]
    have h3 := hper.intervalIntegral_add_eq (β - π) 0
    simp only [sub_add_cancel, zero_add] at h3
    rw [sub_zero, h3]
  rw [h2]
  refine (integral_weight_abs_sin_le (div_pos hw hd)).trans (le_of_eq ?_)
  ring


/-- The scalar product with the vector `(cos φ, sin φ)`. -/
lemma inner_direction (x : Plane) (φ : ℝ) : inner ℝ x (direction φ) = proj φ x := by
  unfold direction proj
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma inner_sub_direction (p q : Plane) (φ : ℝ) :
    inner ℝ (p - q) (direction φ) = proj φ p - proj φ q := by
  rw [inner_sub_left, inner_direction, inner_direction]

/--
---
conclusion: Lax363997.RandomDirections.expectation_le
---
The length of the projection is $|pq|\,|\sin(\beta-\varphi)|$ for some angle $\beta$. The integral over a quarter of the circle is
computed for $w\ge|pq|$, and it is estimated by the concavity of the sine for $w<|pq|$.
-/
theorem RandomDirections.expectation_le {p q : Plane} (hpq : p ≠ q) {w : ℝ} (hw : 0 < w) :
    1 / (2 * π) * ∫ φ in (0 : ℝ)..(2 * π), max (1 - |inner ℝ (p - q) (direction φ)| / w) 0 ≤
      π / 8 * (w / dist p q) := by
  simp only [inner_sub_direction]
  have hπ := pi_pos
  have hcont : Continuous fun φ => weight w |proj φ p - proj φ q| :=
    (continuous_weight w).comp ((continuous_proj p).sub (continuous_proj q)).abs
  have hper : Function.Periodic (fun φ => weight w |proj φ p - proj φ q|) π := by
    intro φ
    have h : ∀ x : Plane, proj (φ + π) x = -proj φ x := fun x => by
      unfold proj
      rw [cos_add_pi, sin_add_pi]
      ring
    show weight w |proj (φ + π) p - proj (φ + π) q| = weight w |proj φ p - proj φ q|
    rw [h, h, ← abs_neg]
    congr 2
    ring
  have h1 := hper.intervalIntegral_add_eq π 0
  rw [zero_add, ← two_mul] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 π) (hcont.intervalIntegrable π (2 * π))
  have h3 := integral_weight_half_circle_le hpq hw
  show 1 / (2 * π) * ∫ φ in (0 : ℝ)..(2 * π), weight w |proj φ p - proj φ q| ≤ _
  rw [← h2, h1, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

end Lax363997Proofs
