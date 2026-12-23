import Lax363997.Packing
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Separated sets have few close pairs

Let `|pq| ≥ δ` for all pairs of points of `Q`. We show that `E_ρ(Q) ≤ 4 |Q| ρ / δ²`. The number `1 / |q|` is
compared with the average of `1 / |x|` over the disc of radius `δ / 2` with centre `q`, and these discs are
disjoint subsets of an annulus. The inequality for the average is elementary: the disc is invariant under the
rotation by 90 degrees, and for `|v| ≤ |q| / 2` the average of `1 / |q + v|` over the four rotations of `v` is
at least `1 / |q|`.
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.ClosePairs MeasureTheory Metric

/-! ### The average over four points -/

/-- A lower bound for `1 / r` by a polynomial in `r²`: the Taylor polynomial of degree three of
`x ↦ x ^ (-1/2)` at `x = 1`. The difference is `(r - 1)⁴ (5 r³ + 20 r² + 29 r + 16) / (16 r)`. -/
lemma taylor_le_inv {r : ℝ} (hr : 0 < r) :
    (35 - 35 * r ^ 2 + 21 * (r ^ 2) ^ 2 - 5 * (r ^ 2) ^ 3) / 16 ≤ r⁻¹ := by
  have h1 : 0 ≤ (r - 1) ^ 4 * (5 * r ^ 3 + 20 * r ^ 2 + 29 * r + 16) :=
    mul_nonneg (by positivity) (by positivity)
  rw [← one_div, le_div_iff₀ hr]
  nlinarith [h1]

/-- Two opposite points: if `r₁² = M² (1 + x)` and `r₂² = M² (1 - x)`, then
`1 / r₁ + 1 / r₂ ≥ (2 + (3/4) x²) / M`. -/
lemma pair_le {M r₁ r₂ x : ℝ} (hM : 0 < M) (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (e₁ : r₁ ^ 2 = M ^ 2 * (1 + x)) (e₂ : r₂ ^ 2 = M ^ 2 * (1 - x)) :
    (2 + 3 / 4 * x ^ 2) / M ≤ r₁⁻¹ + r₂⁻¹ := by
  have a₁ : (r₁ / M) ^ 2 = 1 + x := by
    rw [div_pow, e₁]
    field_simp
  have a₂ : (r₂ / M) ^ 2 = 1 - x := by
    rw [div_pow, e₂]
    field_simp
  have b₁ := taylor_le_inv (div_pos h₁ hM)
  have b₂ := taylor_le_inv (div_pos h₂ hM)
  rw [a₁, inv_div] at b₁
  rw [a₂, inv_div] at b₂
  rw [div_le_iff₀ hM]
  have h : (r₁⁻¹ + r₂⁻¹) * M = M / r₁ + M / r₂ := by ring
  rw [h]
  nlinarith [b₁, b₂]

/-- The remaining inequality in one variable. The constant `5 / 4` corresponds to
`|v| ≤ |q| / 2`. -/
lemma four_div_le {n M : ℝ} (hn : 0 < n) (hnM : n ≤ M) (hM : 4 * M ^ 2 ≤ 5 * n ^ 2) :
    4 / n ≤ (4 + 3 * (n ^ 2 * (M ^ 2 - n ^ 2)) / M ^ 4) / M := by
  have hMpos : 0 < M := hn.trans_le hnM
  have h1 : M ≤ 113 / 100 * n := by
    by_contra h
    push Not at h
    nlinarith
  have h2 : 5 * M ^ 2 ≤ 3 * n * (M + n) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_pos hMpos hn).le]
  have h3 : 4 * M ^ 4 ≤ 3 * n ^ 3 * (M + n) := by
    have h4 : 4 * M ^ 2 * M ^ 2 ≤ 5 * n ^ 2 * M ^ 2 :=
      mul_le_mul_of_nonneg_right hM (sq_nonneg M)
    have h5 : n ^ 2 * (5 * M ^ 2) ≤ n ^ 2 * (3 * n * (M + n)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg n)
    nlinarith
  have h6 : (4 + 3 * (n ^ 2 * (M ^ 2 - n ^ 2)) / M ^ 4) / M - 4 / n =
      (M - n) * (3 * n ^ 3 * (M + n) - 4 * M ^ 4) / (n * M ^ 5) := by
    field_simp
    ring
  have h7 : 0 ≤ (M - n) * (3 * n ^ 3 * (M + n) - 4 * M ^ 4) / (n * M ^ 5) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hnM) (sub_nonneg.2 h3)) (by positivity)
  linarith

/-- The rotation of the plane by 90 degrees. -/
noncomputable def rot : Plane →ₗ[ℝ] Plane where
  toFun v := !₂[-v 1, v 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

lemma norm_sq (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

@[simp] lemma rot_zero (v : Plane) : rot v 0 = -v 1 := rfl

@[simp] lemma rot_one (v : Plane) : rot v 1 = v 0 := rfl

lemma norm_rot (v : Plane) : ‖rot v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq, norm_sq, rot_zero, rot_one]
  ring

/-- The average of `1 / |q + v|` over the four rotations of `v` is at least `1 / |q|`
if `|v| ≤ |q| / 2`. -/
lemma four_div_norm_le {q v : Plane} (hq : 0 < ‖q‖) (hv : 2 * ‖v‖ ≤ ‖q‖) :
    4 / ‖q‖ ≤ ‖q + v‖⁻¹ + ‖q + rot v‖⁻¹ + ‖q + rot (rot v)‖⁻¹ + ‖q + rot (rot (rot v))‖⁻¹ := by
  have hpos : ∀ u : Plane, ‖u‖ = ‖v‖ → 0 < ‖q + u‖ := by
    intro u hu
    have h := norm_sub_norm_le q (-u)
    rw [sub_neg_eq_add, norm_neg, hu] at h
    have := norm_nonneg v
    linarith
  have p₁ := hpos v rfl
  have p₂ := hpos (rot v) (norm_rot v)
  have p₃ := hpos (rot (rot v)) (by rw [norm_rot, norm_rot])
  have p₄ := hpos (rot (rot (rot v))) (by rw [norm_rot, norm_rot, norm_rot])
  have hv0 := norm_nonneg v
  set M : ℝ := √(‖q‖ ^ 2 + ‖v‖ ^ 2) with hM
  have hM2 : M ^ 2 = ‖q‖ ^ 2 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hqM : ‖q‖ ≤ M := Real.le_sqrt_of_sq_le (by nlinarith)
  have hMpos : 0 < M := hq.trans_le hqM
  have hM5 : 4 * M ^ 2 ≤ 5 * ‖q‖ ^ 2 := by nlinarith
  have hqn := norm_sq q
  have hvn := norm_sq v
  -- the two scalar products
  set x : ℝ := 2 * (q 0 * v 0 + q 1 * v 1) / M ^ 2 with hx
  set y : ℝ := 2 * (q 1 * v 0 - q 0 * v 1) / M ^ 2 with hy
  have hMx : M ^ 2 * x = 2 * (q 0 * v 0 + q 1 * v 1) := by
    rw [hx]
    field_simp
  have hMy : M ^ 2 * y = 2 * (q 1 * v 0 - q 0 * v 1) := by
    rw [hy]
    field_simp
  have e₁ : ‖q + v‖ ^ 2 = M ^ 2 * (1 + x) := by
    rw [mul_add, hMx, mul_one, hM2, hqn, hvn, norm_sq]
    simp only [PiLp.add_apply]
    ring
  have e₂ : ‖q + rot v‖ ^ 2 = M ^ 2 * (1 + y) := by
    rw [mul_add, hMy, mul_one, hM2, hqn, hvn, norm_sq]
    simp only [PiLp.add_apply, rot_zero, rot_one]
    ring
  have e₃ : ‖q + rot (rot v)‖ ^ 2 = M ^ 2 * (1 - x) := by
    rw [mul_sub, hMx, mul_one, hM2, hqn, hvn, norm_sq]
    simp only [PiLp.add_apply, rot_zero, rot_one]
    ring
  have e₄ : ‖q + rot (rot (rot v))‖ ^ 2 = M ^ 2 * (1 - y) := by
    rw [mul_sub, hMy, mul_one, hM2, hqn, hvn, norm_sq]
    simp only [PiLp.add_apply, rot_zero, rot_one]
    ring
  have h₁ := pair_le hMpos p₁ p₃ e₁ e₃
  have h₂ := pair_le hMpos p₂ p₄ e₂ e₄
  have hxy : x ^ 2 + y ^ 2 = 4 * (‖q‖ ^ 2 * (M ^ 2 - ‖q‖ ^ 2)) / M ^ 4 := by
    have : M ^ 2 - ‖q‖ ^ 2 = ‖v‖ ^ 2 := by rw [hM2]; ring
    rw [this, hqn, hvn, hx, hy]
    field_simp
    ring
  have h₃ : (2 + 3 / 4 * x ^ 2) / M + (2 + 3 / 4 * y ^ 2) / M =
      (4 + 3 * (‖q‖ ^ 2 * (M ^ 2 - ‖q‖ ^ 2)) / M ^ 4) / M := by
    rw [← add_div]
    congr 1
    linear_combination (3 / 4) * hxy
  have h₄ := four_div_le hq hqM hM5
  linarith

/-! ### The average over a disc -/

lemma isometry_rot : Isometry rot :=
  AddMonoidHomClass.isometry_of_norm rot norm_rot

/-- The rotation preserves the area, because its square is `-1`. -/
lemma measurePreserving_rot : MeasurePreserving rot (volume : Measure Plane) volume := by
  have h1 : rot ∘ₗ rot = (-1 : ℝ) • LinearMap.id := by
    ext v i
    fin_cases i <;> simp [rot]
  have h2 : LinearMap.det rot * LinearMap.det rot = 1 := by
    rw [← LinearMap.det_comp, h1, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  have h3 : LinearMap.det rot ≠ 0 := by
    intro h
    rw [h, zero_mul] at h2
    exact zero_ne_one h2
  refine ⟨isometry_rot.continuous.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume h3]
  have h4 : |(LinearMap.det rot)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 h2 with h | h <;> rw [h] <;> norm_num
  rw [h4, ENNReal.ofReal_one, one_smul]

lemma integral_ball_rot (r : ℝ) (F : Plane → ℝ) :
    ∫ v in ball (0 : Plane) r, F (rot v) = ∫ v in ball (0 : Plane) r, F v := by
  have h := measurePreserving_rot.setIntegral_preimage_emb
    isometry_rot.isClosedEmbedding.measurableEmbedding F (ball 0 r)
  have h1 : rot ⁻¹' ball (0 : Plane) r = ball 0 r := by
    ext v
    simp [norm_rot]
  rwa [h1] at h

lemma integral_ball_translate (q : Plane) (r : ℝ) (F : Plane → ℝ) :
    ∫ v in ball (0 : Plane) r, F (q + v) = ∫ x in ball q r, F x := by
  have h := (measurePreserving_add_left (volume : Measure Plane) q).setIntegral_preimage_emb
    (measurableEmbedding_addLeft q) F (ball q r)
  have h1 : (fun v => q + v) ⁻¹' ball q r = ball (0 : Plane) r := by
    ext v
    simp [mem_ball, dist_eq_norm]
  rwa [h1] at h

/-- If `|q| ≥ δ`, then `1 / |q|` is at most the average of `1 / |x|` over the disc of radius
`δ / 2` with centre `q`. -/
lemma div_norm_le_integral {δ : ℝ} (hδ : 0 < δ) {q : Plane} (hq : δ ≤ ‖q‖) :
    volume.real (ball (0 : Plane) (δ / 2)) / ‖q‖ ≤ ∫ x in ball q (δ / 2), ‖x‖⁻¹ := by
  have hq0 : 0 < ‖q‖ := hδ.trans_le hq
  -- the four rotated functions are integrable
  have hint : ∀ R : Plane → Plane, Continuous R → (∀ v, ‖R v‖ = ‖v‖) →
      IntegrableOn (fun v => ‖q + R v‖⁻¹) (ball (0 : Plane) (δ / 2)) := by
    intro R hR hRn
    refine IntegrableOn.mono_set (t := closedBall 0 (δ / 2)) ?_ ball_subset_closedBall
    have hc : Continuous fun v => ‖q + R v‖ := (continuous_const.add hR).norm
    refine (hc.continuousOn.inv₀ fun v hv => ?_).integrableOn_compact (isCompact_closedBall _ _)
    have h1 : ‖v‖ ≤ δ / 2 := by simpa using hv
    have h2 := norm_sub_norm_le q (-R v)
    rw [sub_neg_eq_add, norm_neg, hRn] at h2
    exact (by linarith : 0 < ‖q + R v‖).ne'
  have hcr : Continuous rot := isometry_rot.continuous
  have i₁ := hint (fun v => v) continuous_id fun _ => rfl
  have i₂ := hint (fun v => rot v) hcr norm_rot
  have i₃ := hint (fun v => rot (rot v)) (hcr.comp hcr) fun v => by rw [norm_rot, norm_rot]
  have i₄ := hint (fun v => rot (rot (rot v))) (hcr.comp (hcr.comp hcr))
    fun v => by rw [norm_rot, norm_rot, norm_rot]
  -- their integrals agree
  have e₁ := integral_ball_translate q (δ / 2) fun x => ‖x‖⁻¹
  have e₂ := integral_ball_rot (δ / 2) fun v => ‖q + v‖⁻¹
  have e₃ := integral_ball_rot (δ / 2) fun v => ‖q + rot v‖⁻¹
  have e₄ := integral_ball_rot (δ / 2) fun v => ‖q + rot (rot v)‖⁻¹
  have hmono : ∫ _ in ball (0 : Plane) (δ / 2), 4 / ‖q‖ ≤ ∫ v in ball (0 : Plane) (δ / 2),
      (‖q + v‖⁻¹ + ‖q + rot v‖⁻¹ + ‖q + rot (rot v)‖⁻¹ + ‖q + rot (rot (rot v))‖⁻¹) := by
    refine setIntegral_mono_on ?_ (((i₁.add i₂).add i₃).add i₄) measurableSet_ball fun v hv => ?_
    · exact integrableOn_const measure_ball_lt_top.ne
    · have h1 : ‖v‖ < δ / 2 := by simpa using hv
      exact four_div_norm_le hq0 (by linarith)
  rw [setIntegral_const, smul_eq_mul,
    integral_add (f := fun v => ‖q + v‖⁻¹ + ‖q + rot v‖⁻¹ + ‖q + rot (rot v)‖⁻¹)
      ((i₁.add i₂).add i₃) i₄,
    integral_add (f := fun v => ‖q + v‖⁻¹ + ‖q + rot v‖⁻¹) (i₁.add i₂) i₃,
    integral_add i₁ i₂] at hmono
  have h : volume.real (ball (0 : Plane) (δ / 2)) * (4 / ‖q‖) =
      4 * (volume.real (ball (0 : Plane) (δ / 2)) / ‖q‖) := by ring
  rw [h] at hmono
  linarith

/-! ### The integral over an annulus -/

/-- The annulus `a ≤ |x| ≤ b`. -/
def annulus (a b : ℝ) : Set Plane := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

lemma measurableSet_annulus (a b : ℝ) : MeasurableSet (annulus a b) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

lemma integrableOn_annulus {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun x : Plane => ‖x‖⁻¹) (annulus a b) := by
  refine ContinuousOn.integrableOn_compact ?_ ?_
  · refine (isCompact_closedBall (0 : Plane) b).of_isClosed_subset ?_ fun x hx => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · simpa using hx.2
  · exact ContinuousOn.inv₀ continuous_norm.continuousOn fun x hx => (ha.trans_le hx.1).ne'

/-- The integral of `1 / |x|` over the annulus is `2 (b - a)` times the area of the unit disc. -/
lemma integral_annulus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in annulus a b, ‖x‖⁻¹ = 2 * volume.real (ball (0 : Plane) 1) * (b - a) := by
  have h1 : ∫ x in annulus a b, ‖x‖⁻¹ =
      ∫ x : Plane, (Set.Icc a b).indicator (fun t : ℝ => t⁻¹) ‖x‖ := by
    rw [← integral_indicator (measurableSet_annulus a b)]
    rfl
  have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 - 1) • (Set.Icc a b).indicator (fun t : ℝ => t⁻¹) y =
      b - a := by
    have h3 : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (2 - 1) • (Set.Icc a b).indicator (fun t : ℝ => t⁻¹) y =
        (Set.Icc a b).indicator (fun _ => (1 : ℝ)) y := by
      intro y hy
      by_cases h : y ∈ Set.Icc a b
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        simp [(Set.mem_Ioi.1 hy).ne']
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h3, setIntegral_indicator measurableSet_Icc]
    have h4 : Set.Ioi (0 : ℝ) ∩ Set.Icc a b = Set.Icc a b :=
      Set.inter_eq_right.2 fun y hy => ha.trans_le hy.1
    rw [h4]
    simp [hab]
  rw [h1, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin, h2]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-! ### The energy -/

/-- The sum of `1 / |pq|` over all points `q ≠ p` at distance at most `ρ` from `p` is at most
`8 ρ / δ²`. -/
lemma sum_inv_dist_le {T : Finset Plane} {p : Plane} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (h₁ : ∀ q ∈ T, δ ≤ dist p q) (h₂ : ∀ q ∈ T, dist p q ≤ ρ)
    (h₃ : ∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → δ ≤ dist q q') :
    ∑ q ∈ T, 1 / dist p q ≤ 8 * ρ / δ ^ 2 := by
  have hd : ∀ q, dist p q = ‖q - p‖ := fun q => by rw [dist_comm, dist_eq_norm]
  have hδ2 : 0 < δ / 2 := by linarith
  -- the discs of radius `δ / 2` are disjoint and lie in the annulus
  have hsub : ∀ q ∈ T, ball (q - p) (δ / 2) ⊆ annulus (δ / 2) (ρ + δ / 2) := by
    intro q hq x hx
    have h4 := h₁ q hq
    have h5 := h₂ q hq
    rw [hd] at h4 h5
    rw [mem_ball, dist_eq_norm] at hx
    have h6 := norm_sub_norm_le (q - p) x
    have h7 := norm_sub_norm_le x (q - p)
    rw [norm_sub_rev (q - p) x] at h6
    exact ⟨by linarith, by linarith⟩
  have hdisj : Set.Pairwise (T : Set Plane) (Function.onFun Disjoint fun q => ball (q - p) (δ / 2)) := by
    intro q hq q' hq' hne
    refine ball_disjoint_ball ?_
    rw [add_halves, dist_sub_right]
    exact h₃ q hq q' hq' hne
  have hint := integrableOn_annulus hδ2 (ρ + δ / 2)
  have hsum : ∑ q ∈ T, ∫ x in ball (q - p) (δ / 2), ‖x‖⁻¹ ≤
      2 * volume.real (ball (0 : Plane) 1) * ρ := by
    rw [← integral_biUnion_finset T (fun q _ => measurableSet_ball) hdisj
      fun q hq => hint.mono_set (hsub q hq)]
    refine (setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => by positivity)
      (Filter.Eventually.of_forall fun x hx => Set.iUnion₂_subset hsub hx)).trans_eq ?_
    rw [integral_annulus hδ2 (by linarith)]
    ring
  have hV : 0 < volume.real (ball (0 : Plane) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hVδ : volume.real (ball (0 : Plane) (δ / 2)) =
      (δ / 2) ^ 2 * volume.real (ball (0 : Plane) 1) := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
      Measure.addHaar_real_closedBall volume _ hδ2.le, finrank_euclideanSpace_fin]
  have hle : ∑ q ∈ T, (δ / 2) ^ 2 * volume.real (ball (0 : Plane) 1) * (1 / dist p q) ≤
      2 * volume.real (ball (0 : Plane) 1) * ρ := by
    refine (Finset.sum_le_sum fun q hq => ?_).trans hsum
    have h4 := h₁ q hq
    rw [hd] at h4 ⊢
    rw [← hVδ, mul_one_div]
    exact div_norm_le_integral hδ h4
  rw [← Finset.mul_sum] at hle
  rw [le_div_iff₀ (by positivity)]
  have h8 : (δ / 2) ^ 2 * volume.real (ball (0 : Plane) 1) * ∑ q ∈ T, 1 / dist p q =
      volume.real (ball (0 : Plane) 1) / 4 * ((∑ q ∈ T, 1 / dist p q) * δ ^ 2) := by ring
  have h9 : 2 * volume.real (ball (0 : Plane) 1) * ρ =
      volume.real (ball (0 : Plane) 1) / 4 * (8 * ρ) := by ring
  rw [h8, h9] at hle
  exact le_of_mul_le_mul_left hle (by positivity)

/-- **Lemma 8**, for an arbitrary smallest distance `δ`. -/
lemma energy_le_aux {Q : Finset Plane} {δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → δ ≤ dist p q) {ρ : ℝ} (hρ : 0 < ρ) :
    energy ρ Q ≤ 4 * Q.card * ρ / δ ^ 2 := by
  classical
  have h1 : ∑ e ∈ Q.offDiag with dist e.1 e.2 ≤ ρ, 1 / dist e.1 e.2 =
      ∑ p ∈ Q, ∑ q ∈ Q with p ≠ q ∧ dist p q ≤ ρ, 1 / dist p q := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun e _ => ⟨e.1, e.2⟩) (fun s _ => (s.1, s.2)) ?_ ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
      obtain ⟨h3, h4, h5⟩ := Finset.mem_offDiag.1 h1
      exact Finset.mem_sigma.2 ⟨h3, Finset.mem_filter.2 ⟨h4, h5, h2⟩⟩
    · intro s hs
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hs
      obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 h2
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h1, h3, h4⟩, h5⟩
    · intro e _
      rfl
    · intro s _
      rfl
    · intro e _
      rfl
  have h2 : ∑ p ∈ Q, ∑ q ∈ Q with p ≠ q ∧ dist p q ≤ ρ, 1 / dist p q ≤
      ∑ _p ∈ Q, 8 * ρ / δ ^ 2 := by
    refine Finset.sum_le_sum fun p hp => ?_
    refine sum_inv_dist_le hδ hρ.le (fun q hq => ?_) (fun q hq => ?_) fun q hq q' hq' hne => ?_
    · obtain ⟨h3, h4, -⟩ := Finset.mem_filter.1 hq
      exact hQ p hp q h3 h4
    · exact (Finset.mem_filter.1 hq).2.2
    · exact hQ q (Finset.mem_filter.1 hq).1 q' (Finset.mem_filter.1 hq').1 hne
  unfold energy
  rw [h1]
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : 4 * (Q.card : ℝ) * ρ / δ ^ 2 = Q.card * (8 * ρ / δ ^ 2) / 2 := by ring
  rw [h3]
  linarith


/--
---
conclusion: Lax363997.Packing.energy_le
---
For a point $p$ the terms $1/|pq|$ are compared with the averages of $1/|x-p|$ over the discs of radius
$\frac12$ with the centres $q$. These discs are disjoint and lie in an annulus around $p$.
-/
theorem Packing.energy_le {Q : Finset Plane} (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 1 ≤ dist p q)
    {ρ : ℝ} (hρ : 0 < ρ) : energy ρ Q ≤ 4 * Q.card * ρ := by
  have h := energy_le_aux one_pos hQ hρ
  rwa [one_pow, div_one] at h

end Lax363997Proofs
