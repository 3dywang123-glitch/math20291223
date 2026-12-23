import Lax363997.LongMembers
import Lax363997.RandomPoints
import Lax363997Proofs.Basic
import Lax363997Proofs.Packing
import Lax363997Proofs.Slopes
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic

/-!
# Hereditary patterns in random point sets

Let `μ` be a probability measure on the plane which is absolutely continuous with respect to the
Lebesgue measure, and let `P` be the set of `n` independent `μ`-random points. We show that the
expected number of members of a hereditary pattern of type `(g, h)` in `P` is at least `κ n²`,
where `κ > 0` depends only on `μ` and `g`.
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.ClosePairs Lax363997.GeneratedHoles Real MeasureTheory Metric ProbabilityTheory
open scoped ENNReal

/-! ### Random points are in general position -/

lemma det_eq_zero_of_collinear {p a b : Plane} (h : Collinear ℝ ({p, a, b} : Set Plane)) :
    det (a - p) (b - p) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p) (by simp)).1 h
  obtain ⟨r, hr⟩ := hv a (by simp)
  obtain ⟨t, ht⟩ := hv b (by simp)
  have ha : a - p = r • v := by rw [hr]; simp
  have hb : b - p = t • v := by rw [ht]; simp
  rw [ha, hb]
  unfold det
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- A line has area zero. -/
lemma volume_det_eq_zero {u v : Plane} (huv : v ≠ u) :
    volume {w : Plane | det (v - u) (w - u) = 0} = 0 := by
  let L : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun w => det (v - u) w
      map_add' := fun x y => by
        unfold det
        simp only [PiLp.add_apply]
        ring
      map_smul' := fun c x => by
        unfold det
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hL : ∀ w, L w = det (v - u) w := fun _ => rfl
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro h
    have h1 : rot (v - u) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hL] at h1
    have h2 : det (v - u) (rot (v - u)) = ‖v - u‖ ^ 2 := by
      unfold det
      rw [rot_zero, rot_one, norm_sq]
      ring
    rw [h2] at h1
    exact huv (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h1)))
  have hs : AffineSubspace.mk' u (LinearMap.ker L) ≠ ⊤ := by
    intro h
    apply hker
    have h1 := congrArg AffineSubspace.direction h
    rwa [AffineSubspace.direction_mk', AffineSubspace.direction_top] at h1
  have h0 := Measure.addHaar_affineSubspace (volume : Measure Plane) _ hs
  have hset : ((AffineSubspace.mk' u (LinearMap.ker L) : AffineSubspace ℝ Plane) : Set Plane) =
      {w : Plane | det (v - u) (w - u) = 0} := by
    ext w
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, hL, vsub_eq_sub]
    rfl
  rwa [hset] at h0

lemma continuous_det : Continuous fun q : (Plane × Plane) × Plane =>
    det (q.1.2 - q.1.1) (q.2 - q.1.1) := by
  unfold det
  simp only [PiLp.sub_apply]
  fun_prop

section

variable (μ : Measure Plane) [IsProbabilityMeasure μ] {n : ℕ}

/-- The joint distribution of two different points. -/
lemma map_pair {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => μ).map (fun x => (x i, x j)) = μ.prod μ := by
  have h := (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)).indepFun hij
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 h
  have h2 : (Measure.pi fun _ : Fin n => μ).map (fun x => x i) = μ :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
  have h3 : (Measure.pi fun _ : Fin n => μ).map (fun x => x j) = μ :=
    (measurePreserving_eval (fun _ : Fin n => μ) j).map_eq
  rw [h1, h2, h3]

/-- The joint distribution of three different points. -/
lemma map_triple {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Measure.pi fun _ : Fin n => μ).map (fun x => ((x i, x j), x k)) = (μ.prod μ).prod μ := by
  have h := (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)).indepFun_prodMk (fun i => measurable_pi_apply i) i j k hik hjk
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
    (measurable_pi_apply k).aemeasurable).1 h
  have h3 : (Measure.pi fun _ : Fin n => μ).map (fun x => x k) = μ :=
    (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
  rw [h1, map_pair μ hij, h3]

/-- Almost surely the `n` random points are different and in general position. -/
lemma ae_generalPosition (hμ : μ ≪ volume) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ),
      Function.Injective x ∧ GeneralPosition (Finset.univ.image x) := by
  -- two points are different
  have h1 : ∀ i j : Fin n, i ≠ j → ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), x i ≠ x j := by
    intro i j hij
    have hm : MeasurableSet {p : Plane × Plane | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have h0 : μ.prod μ {p : Plane × Plane | p.1 = p.2} = 0 := by
      rw [Measure.measure_prod_null hm]
      refine Filter.Eventually.of_forall fun u => ?_
      have : Prod.mk u ⁻¹' {p : Plane × Plane | p.1 = p.2} = {u} := by
        ext v
        simp [eq_comm]
      show μ (Prod.mk u ⁻¹' {p : Plane × Plane | p.1 = p.2}) = 0
      rw [this]
      exact hμ (measure_singleton u)
    rw [← map_pair μ hij, Measure.map_apply
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hm] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  -- three points are not collinear
  have h2 : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), det (x j - x i) (x k - x i) ≠ 0 := by
    intro i j k hij hik hjk
    have hm : MeasurableSet {q : (Plane × Plane) × Plane |
        det (q.1.2 - q.1.1) (q.2 - q.1.1) = 0} :=
      (isClosed_eq continuous_det continuous_const).measurableSet
    have h0 : (μ.prod μ).prod μ {q : (Plane × Plane) × Plane |
        det (q.1.2 - q.1.1) (q.2 - q.1.1) = 0} = 0 := by
      rw [Measure.measure_prod_null hm]
      have h3 : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
        have h4 := h1 i j hij
        rw [← map_pair μ hij]
        exact (ae_map_iff ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
          (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 h4
      filter_upwards [h3] with p hp
      show μ {w : Plane | det (p.2 - p.1) (w - p.1) = 0} = 0
      exact hμ (volume_det_eq_zero hp.symm)
    rw [← map_triple μ hij hik hjk, Measure.map_apply
      (((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k))
      hm] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have h1' : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
    simp only [ae_all_iff]
    exact h1
  have h2' : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      det (x j - x i) (x k - x i) ≠ 0 := by
    simp only [ae_all_iff]
    exact h2
  filter_upwards [h1', h2'] with x hx hx'
  refine ⟨fun i j hij => by_contra fun hne => hx i j hne hij, ?_⟩
  intro a ha b hb c hc hab hac hbc hcol
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
  exact hx' i j k (fun h => hab (congrArg x h)) (fun h => hac (congrArg x h))
    (fun h => hbc (congrArg x h)) (det_eq_zero_of_collinear hcol)

end

/-! ### The expected energy -/

/-- The integral of `1 / |u - v|` over the disc of radius `ρ` with centre `u`. -/
lemma lintegral_inv_dist (u : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ v in closedBall u ρ, ENNReal.ofReal (1 / dist u v) =
      ENNReal.ofReal (2 * volume.real (ball (0 : Plane) 1) * ρ) := by
  set f : ℝ → ℝ := (Set.Iic ρ).indicator fun t => t⁻¹ with hf
  have h1 : ∀ v : Plane, (closedBall u ρ).indicator
      (fun v => ENNReal.ofReal (1 / dist u v)) v = ENNReal.ofReal (f ‖v - u‖) := by
    intro v
    rw [hf]
    by_cases hv : v ∈ closedBall u ρ
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem, one_div, dist_comm, dist_eq_norm]
      rwa [mem_closedBall, dist_eq_norm] at hv
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem, ENNReal.ofReal_zero]
      rwa [mem_closedBall, dist_eq_norm] at hv
  have h2 : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (2 - 1) • f y =
      (Set.Iic ρ).indicator (fun _ => (1 : ℝ)) y := by
    intro y hy
    rw [hf]
    by_cases h : y ∈ Set.Iic ρ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp [(Set.mem_Ioi.1 hy).ne']
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
  have hint : Integrable (fun x : Plane => f ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin,
      integrableOn_congr_fun h2 measurableSet_Ioi, IntegrableOn,
      integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    exact integrable_const _
  have hval : ∫ x : Plane, f ‖x‖ = 2 * volume.real (ball (0 : Plane) 1) * ρ := by
    rw [integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin,
      setIntegral_congr_fun measurableSet_Ioi h2, setIntegral_indicator measurableSet_Iic,
      Set.Ioi_inter_Iic]
    simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hρ,
      sub_zero, smul_eq_mul, mul_one, nsmul_eq_mul]
    push_cast
    ring
  rw [← lintegral_indicator measurableSet_closedBall, lintegral_congr h1,
    lintegral_sub_right_eq_self (fun x : Plane => ENNReal.ofReal (f ‖x‖)) u,
    ← ofReal_integral_eq_lintegral_ofReal hint, hval]
  exact Filter.Eventually.of_forall fun x =>
    Set.indicator_apply_nonneg fun _ => inv_nonneg.2 (norm_nonneg x)

/-- The contribution of an ordered pair of points to the energy, if both points lie in `G`. -/
noncomputable def pairTerm (G : Set Plane) (ρ : ℝ) (p : Plane × Plane) : ℝ≥0∞ :=
  {p : Plane × Plane | p.1 ∈ G ∧ p.2 ∈ G ∧ dist p.1 p.2 ≤ ρ}.indicator
    (fun p => ENNReal.ofReal (1 / dist p.1 p.2)) p

lemma measurable_pairTerm {G : Set Plane} (hG : MeasurableSet G) (ρ : ℝ) :
    Measurable (pairTerm G ρ) := by
  unfold pairTerm
  refine Measurable.indicator ?_ ?_
  · exact (measurable_const.div (measurable_fst.dist measurable_snd)).ennreal_ofReal
  · exact (measurable_fst hG).inter ((measurable_snd hG).inter
      (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const))

/-- If the density of `μ` is at most `A` on `G`, then the expected contribution of a pair of
independent random points to the energy is at most a constant times `ρ`. -/
lemma lintegral_pairTerm_le (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {G : Set Plane} (hG : MeasurableSet G) {A : ℝ} (hA : 0 ≤ A)
    (hGA : ∀ v ∈ G, μ.rnDeriv volume v ≤ ENNReal.ofReal A) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ p, pairTerm G ρ p ∂(μ.prod μ) ≤
      ENNReal.ofReal (A * (2 * volume.real (ball (0 : Plane) 1) * ρ)) := by
  rw [lintegral_prod _ (measurable_pairTerm hG ρ).aemeasurable]
  have h1 : ∀ u : Plane, ∫⁻ v, pairTerm G ρ (u, v) ∂μ ≤
      ENNReal.ofReal (A * (2 * volume.real (ball (0 : Plane) 1) * ρ)) := by
    intro u
    have hm : Measurable fun v => pairTerm G ρ (u, v) :=
      (measurable_pairTerm hG ρ).comp measurable_prodMk_left
    calc ∫⁻ v, pairTerm G ρ (u, v) ∂μ
        = ∫⁻ v, pairTerm G ρ (u, v) ∂(volume.withDensity (μ.rnDeriv volume)) := by
          rw [Measure.withDensity_rnDeriv_eq μ volume hμ]
      _ = ∫⁻ v, (μ.rnDeriv volume * fun v => pairTerm G ρ (u, v)) v :=
          lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hm
      _ ≤ ∫⁻ v, ENNReal.ofReal A *
            (closedBall u ρ).indicator (fun v => ENNReal.ofReal (1 / dist u v)) v := by
          refine lintegral_mono fun v => ?_
          simp only [Pi.mul_apply]
          unfold pairTerm
          by_cases hv : (u, v) ∈ {p : Plane × Plane | p.1 ∈ G ∧ p.2 ∈ G ∧ dist p.1 p.2 ≤ ρ}
          · rw [Set.indicator_of_mem hv, Set.indicator_of_mem]
            · exact mul_le_mul_left (hGA v hv.2.1) _
            · rw [mem_closedBall, dist_comm]
              exact hv.2.2
          · rw [Set.indicator_of_notMem hv, mul_zero]
            exact zero_le
      _ = ENNReal.ofReal (A * (2 * volume.real (ball (0 : Plane) 1) * ρ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_indicator measurableSet_closedBall, lintegral_inv_dist u hρ,
            ENNReal.ofReal_mul hA]
  calc ∫⁻ u, ∫⁻ v, pairTerm G ρ (u, v) ∂μ ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (A * (2 * volume.real (ball (0 : Plane) 1) * ρ)) ∂μ :=
        lintegral_mono h1
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- The choice of the disc and of the bound for the density. -/
lemma exists_disc (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ A : ℝ, 0 ≤ A ∧ 0 < μ.real (closedBall 0 r) ∧
      μ.real (closedBall 0 r ∩ {v | ENNReal.ofReal A < μ.rnDeriv volume v}) ≤
        ε * μ.real (closedBall 0 r) := by
  -- the disc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < μ (closedBall (0 : Plane) k) := by
    by_contra hcon
    push Not at hcon
    have h1 : μ (⋃ k : ℕ, closedBall (0 : Plane) k) = 0 :=
      measure_iUnion_null fun k => le_antisymm (hcon k) zero_le
    rw [iUnion_closedBall_nat, measure_univ] at h1
    exact one_ne_zero h1
  have hk' : 0 < μ (closedBall (0 : Plane) (k + 1 : ℝ)) :=
    hk.trans_le (measure_mono (closedBall_subset_closedBall (by linarith)))
  have hb : 0 < μ.real (closedBall (0 : Plane) (k + 1 : ℝ)) :=
    ENNReal.toReal_pos hk'.ne' (measure_ne_top _ _)
  -- the density is large only on a small set
  have hanti : Antitone fun j : ℕ => {v | ENNReal.ofReal j < μ.rnDeriv volume v} := by
    intro i j hij v hv
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by exact_mod_cast hij)) hv
  have hmeas : ∀ j : ℕ, NullMeasurableSet {v | ENNReal.ofReal j < μ.rnDeriv volume v} μ :=
    fun j => (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)).nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  have hzero : μ (⋂ j : ℕ, {v | ENNReal.ofReal j < μ.rnDeriv volume v}) = 0 := by
    have h1 : ∀ᵐ v ∂μ, μ.rnDeriv volume v < ∞ := hμ.ae_le (Measure.rnDeriv_lt_top μ volume)
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro v hv
    rw [Set.mem_ofPred_eq, not_lt, top_le_iff]
    by_contra hne
    obtain ⟨j, hj⟩ := exists_nat_gt (μ.rnDeriv volume v).toReal
    have h2 := Set.mem_iInter.1 hv j
    rw [Set.mem_ofPred_eq, ENNReal.ofReal_lt_iff_lt_toReal (Nat.cast_nonneg j) hne] at h2
    exact lt_asymm h2 hj
  rw [hzero] at hlim
  have hpos : 0 < ENNReal.ofReal (ε * μ.real (closedBall (0 : Plane) (k + 1 : ℝ))) :=
    ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  refine ⟨k + 1, by positivity, j, Nat.cast_nonneg j, hb, ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  exact (measure_mono Set.inter_subset_right).trans hj.le

/-! ### Counting points -/

open Classical in
/-- The number of the points `x 0, …, x (n - 1)` in the set `S`. -/
lemma card_filter_image {n : ℕ} {x : Fin n → Plane} (hx : Function.Injective x) (S : Set Plane) :
    (((Finset.univ.image x).filter (· ∈ S)).card : ℝ) =
      ∑ i, S.indicator (fun _ => (1 : ℝ)) (x i) := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hx, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i ∈ S <;> simp [h]

open Classical in
lemma mem_of_mem_sdiff_filter {P : Finset Plane} {B U : Set Plane} {p : Plane}
    (hp : p ∈ P.filter (· ∈ B) \ P.filter (· ∈ U)) : p ∈ P ∧ p ∈ B \ U := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
  exact ⟨h3, h4, fun h5 => h2 (Finset.mem_filter.2 ⟨h3, h5⟩)⟩

open Classical in
lemma energy_le_sum_pairTerm {n : ℕ} {x : Fin n → Plane} (hx : Function.Injective x) {ρ : ℝ}
    {G : Set Plane} {Q : Finset Plane} (hQ : ∀ p ∈ Q, p ∈ Finset.univ.image x ∧ p ∈ G) :
    ENNReal.ofReal (energy ρ Q) ≤
      ∑ e ∈ (Finset.univ : Finset (Fin n)).offDiag, pairTerm G ρ (x e.1, x e.2) := by
  have h1 : energy ρ Q ≤ ∑ e ∈ Q.offDiag with dist e.1 e.2 ≤ ρ, 1 / dist e.1 e.2 := by
    unfold energy
    have h0 : 0 ≤ ∑ e ∈ Q.offDiag with dist e.1 e.2 ≤ ρ, 1 / dist e.1 e.2 :=
      Finset.sum_nonneg fun e _ => by positivity
    linarith
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun e _ => by positivity]
  have h2 : (Q.offDiag.filter fun e => dist e.1 e.2 ≤ ρ) ⊆
      ((Finset.univ : Finset (Fin n)).offDiag.image fun e => (x e.1, x e.2)) := by
    intro e he
    obtain ⟨h3, h4, h5⟩ := Finset.mem_offDiag.1 (Finset.mem_filter.1 he).1
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hQ _ h3).1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hQ _ h4).1
    refine Finset.mem_image.2 ⟨(i, j), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
      fun h => h5 ?_⟩, Prod.ext hi hj⟩
    rw [← hi, ← hj]
    exact congrArg x h
  have h6 : ∀ e ∈ Q.offDiag.filter (fun e => dist e.1 e.2 ≤ ρ),
      ENNReal.ofReal (1 / dist e.1 e.2) = pairTerm G ρ e := by
    intro e he
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 he
    obtain ⟨h5, h7, -⟩ := Finset.mem_offDiag.1 h3
    unfold pairTerm
    rw [Set.indicator_of_mem]
    exact ⟨(hQ _ h5).2, (hQ _ h7).2, h4⟩
  rw [Finset.sum_congr rfl h6]
  refine (Finset.sum_le_sum_of_subset h2).trans_eq ?_
  rw [Finset.sum_image]
  intro e _ e' _ hee
  exact Prod.ext (hx (congrArg Prod.fst hee)) (hx (congrArg Prod.snd hee))

/-! ### The inequality for a fixed set of points -/

open Classical in
/-- The consequence of Theorem 5 which is integrated over all sets of `n` points. -/
lemma pointwise_inequality (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) {r : ℝ} (hr : 0 < r) {B U : Set Plane}
    (hB : B = closedBall 0 r) (hU : U ⊆ B) {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : 0 < s) :
    ρ / (π * r) * (2 * s * (((P.filter (· ∈ B)).card : ℝ) / g - 1 -
      ((P.filter (· ∈ U)).card : ℝ)) - s ^ 2) ≤
      (𝓛.family P).card + ρ * energy ρ (P.filter (· ∈ B) \ P.filter (· ∈ U)) := by
  have hπ := pi_pos
  have hg : 2 ≤ g := h𝓛.1
  have hgR : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  set P' := P.filter (· ∈ B) with hP'
  set Z := P.filter (· ∈ U) with hZ
  have hZP : Z ⊆ P' := fun p hp => Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hp).1, hU (Finset.mem_filter.1 hp).2⟩
  have hE : 0 ≤ energy ρ (P' \ Z) := by
    unfold energy
    exact div_nonneg (Finset.sum_nonneg fun e _ => by positivity) (by norm_num)
  have hN : (0 : ℝ) ≤ (𝓛.family P).card := Nat.cast_nonneg _
  have hm : (P'.card : ℝ) / g - 1 ≤ ((P'.card / g : ℕ) : ℝ) := by
    have h1 : P'.card < g * (P'.card / g) + g := by
      have h3 := Nat.div_add_mod P'.card g
      have h4 := Nat.mod_lt P'.card (by omega : g > 0)
      omega
    have h2 : (P'.card : ℝ) < g * ((P'.card / g : ℕ) : ℝ) + g := by exact_mod_cast h1
    rw [sub_le_iff_le_add, div_le_iff₀ hgR]
    linarith
  rcases Nat.lt_or_ge Z.card (P'.card / g) with hlt | hge
  · -- the main case
    have h5 := Lax363997.LongMembers.card_long_ge 𝓛 h𝓛 (generalPosition_subset hP (Finset.filter_subset _ _)) hZP hlt hρ
    have hsub : 𝓛.family P' ⊆ 𝓛.family P := by
      refine 𝓛.hereditary P hP B (hB ▸ convex_closedBall _ _) P' ?_
      ext p
      simp [hP']
    set d : ℝ := ((P'.card / g : ℕ) : ℝ) - Z.card with hd
    have hd0 : 0 < d := by
      rw [hd, sub_pos]
      exact_mod_cast hlt
    have hQcard : 2 ≤ (P' \ Z).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hZP
      have h2 : P'.card / g * 2 ≤ P'.card :=
        (Nat.mul_le_mul_left _ hg).trans (Nat.div_mul_le_self _ _)
      omega
    have hD0 : 0 < diam (P' \ Z) := diam_pos hQcard
    have hD : diam (P' \ Z) ≤ 2 * r := by
      unfold Lax363997.PointSets.diam
      refine (Metric.diam_mono (fun p hp => ?_) isBounded_closedBall).trans
        (Metric.diam_closedBall (x := (0 : Plane)) hr.le)
      rw [← hB]
      exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)).1).2
    have h6 : (((𝓛.family P').filter fun L => L ⊆ P' \ Z ∧ ρ < diam L).card : ℝ) ≤
        (𝓛.family P).card := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_le_card hsub)
    have h7 : (d ^ 2) / (π * r) ≤ 2 * d ^ 2 / (π * diam (P' \ Z)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc d ^ 2 * (π * diam (P' \ Z)) ≤ d ^ 2 * (π * (2 * r)) := by gcongr
        _ = 2 * d ^ 2 * (π * r) := by ring
    have h8 : 2 * s * ((P'.card : ℝ) / g - 1 - Z.card) - s ^ 2 ≤ d ^ 2 := by
      have h9 : (P'.card : ℝ) / g - 1 - Z.card ≤ d := by linarith
      nlinarith [sq_nonneg (d - s), mul_le_mul_of_nonneg_left h9 hs.le]
    have h10 : ρ / (π * r) * (2 * s * ((P'.card : ℝ) / g - 1 - Z.card) - s ^ 2) ≤
        ρ * (2 * d ^ 2 / (π * diam (P' \ Z))) := by
      calc ρ / (π * r) * (2 * s * ((P'.card : ℝ) / g - 1 - Z.card) - s ^ 2)
          ≤ ρ / (π * r) * d ^ 2 := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = ρ * (d ^ 2 / (π * r)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 hρ.le
    refine h10.trans ?_
    have h11 := h5.trans h6
    have hh : (1 : ℝ) ≤ h := by exact_mod_cast h𝓛.2.1
    set X : ℝ := 2 * d ^ 2 / (π * diam (P' \ Z)) with hX
    set E : ℝ := energy ρ (P' \ Z) with hEdef
    rcases le_or_gt E X with hle | hgt
    · have h12 : ρ * (X - E) ≤ h * ρ * (X - E) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg hρ.le (sub_nonneg.2 hle)) hh
      nlinarith
    · nlinarith
  · -- the trivial case
    have h1 : ((P'.card / g : ℕ) : ℝ) ≤ Z.card := by exact_mod_cast hge
    have h2 : 2 * s * ((P'.card : ℝ) / g - 1 - Z.card) - s ^ 2 ≤ 0 := by
      have h3 : (P'.card : ℝ) / g - 1 - Z.card ≤ 0 := by linarith
      nlinarith [mul_nonneg hs.le (neg_nonneg.2 h3), sq_nonneg s]
    have h4 : ρ / (π * r) * (2 * s * ((P'.card : ℝ) / g - 1 - Z.card) - s ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
    have h5 : 0 ≤ ρ * energy ρ (P' \ Z) := mul_nonneg hρ.le hE
    linarith

/-! ### Proposition 12 -/

lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : Integrable f ν) : ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  linarith [ENNReal.toReal_nonneg (a := ∫⁻ a, ENNReal.ofReal (-f a) ∂ν)]

open Classical in
/--
---
conclusion: Lax363997.RandomPoints.expectation_ge
---
In a disc of positive measure the points at which the density is large are discarded. For the other points the
expectation of $E_\rho$ is of order $\rho n^2$, and the bound for the members of large diameter is
applied with a small constant $\rho$.
-/
theorem RandomPoints.expectation_ge (μ : Measure Plane) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {g : ℕ}
    (hg : 2 ≤ g) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (h : ℕ) (𝓛 : (Fin n → Plane) → HereditaryPattern),
      (∀ x, (𝓛 x).IsOfType g h) →
        ENNReal.ofReal (κ * (n : ℝ) ^ 2) ≤
          ∫⁻ x, (((𝓛 x).family (Finset.univ.image x)).card : ℝ≥0∞)
            ∂(Measure.pi fun _ : Fin n => μ) := by
  classical
  have hπ := pi_pos
  have hgR : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  obtain ⟨r, hr, A, hA, hb, hu⟩ := exists_disc μ hμ (ε := 1 / (8 * g)) (by positivity)
  set B : Set Plane := closedBall 0 r with hB
  set U : Set Plane := B ∩ {v | ENNReal.ofReal A < μ.rnDeriv volume v} with hU
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hUm : MeasurableSet U :=
    hBm.inter (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _))
  set G : Set Plane := B \ U with hG
  have hGm : MeasurableSet G := hBm.diff hUm
  have hGA : ∀ v ∈ G, μ.rnDeriv volume v ≤ ENNReal.ofReal A := by
    intro v hv
    by_contra hlt
    exact hv.2 ⟨hv.1, not_le.1 hlt⟩
  set b : ℝ := μ.real B with hbdef
  set V : ℝ := volume.real (ball (0 : Plane) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  -- the choice of `ρ`: the energy is at most half of the main term
  set T : ℝ := b ^ 2 / (4 * g ^ 2 * π * r) with hT
  have hT0 : 0 < T := by positivity
  set ρ : ℝ := T / (2 * (A * (2 * V) + 1)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρT : A * (2 * V * ρ) ≤ T / 2 := by
    have h1 : A * (2 * V) * ρ ≤ (A * (2 * V) + 1) * ρ := by nlinarith
    have h2 : (A * (2 * V) + 1) * ρ = T / 2 := by
      rw [hρdef]
      field_simp
    calc A * (2 * V * ρ) = A * (2 * V) * ρ := by ring
      _ ≤ T / 2 := h1.trans_eq h2
  refine ⟨ρ * (T / 2), by positivity, ⌈8 * g / (3 * b)⌉₊ + 1, fun n hn h 𝓛 h𝓛 => ?_⟩
  set ν : Measure (Fin n → Plane) := Measure.pi fun _ : Fin n => μ with hν
  have hnN : ⌈8 * g / (3 * b)⌉₊ ≤ n := by omega
  have hnR : 8 * g / (3 * b) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnN)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set s : ℝ := n * b / (2 * g) with hs
  have hs0 : 0 < s := by positivity
  -- the random variables
  set S : (Fin n → Plane) → ℝ := fun x =>
    (∑ i, B.indicator (fun _ => (1 : ℝ)) (x i)) / g - 1 -
      ∑ i, U.indicator (fun _ => (1 : ℝ)) (x i) with hS
  have hindicator : ∀ (W : Set Plane), MeasurableSet W → ∀ i : Fin n,
      Integrable (fun x : Fin n → Plane => W.indicator (fun _ => (1 : ℝ)) (x i)) ν ∧
        ∫ x, W.indicator (fun _ => (1 : ℝ)) (x i) ∂ν = μ.real W := by
    intro W hW i
    have h1 : Integrable (W.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hW
    have h2 := measurePreserving_eval (fun _ : Fin n => μ) i
    refine ⟨h2.integrable_comp_of_integrable h1, ?_⟩
    have h3 : ∫ x, W.indicator (fun _ => (1 : ℝ)) (x i) ∂ν =
        ∫ y, W.indicator (fun _ => (1 : ℝ)) y ∂(ν.map (Function.eval i)) := by
      refine (integral_map h2.measurable.aemeasurable ?_).symm
      rw [h2.map_eq]
      exact h1.aestronglyMeasurable
    rw [h3, h2.map_eq, integral_indicator hW, setIntegral_const, smul_eq_mul, mul_one]
  have hSint : Integrable S ν :=
    (((integrable_finsetSum _ fun i _ => (hindicator B hBm i).1).div_const _).sub
      (integrable_const _)).sub (integrable_finsetSum _ fun i _ => (hindicator U hUm i).1)
  have hSval : ∫ x, S x ∂ν = n * b / g - 1 - n * μ.real U := by
    have h1 : Integrable (fun x : Fin n → Plane =>
        (∑ i, B.indicator (fun _ => (1 : ℝ)) (x i)) / g) ν :=
      (integrable_finsetSum _ fun i _ => (hindicator B hBm i).1).div_const _
    have h2 : Integrable (fun x : Fin n → Plane =>
        ∑ i, U.indicator (fun _ => (1 : ℝ)) (x i)) ν :=
      integrable_finsetSum _ fun i _ => (hindicator U hUm i).1
    have h3 : Integrable (fun x : Fin n → Plane =>
        (∑ i, B.indicator (fun _ => (1 : ℝ)) (x i)) / g - 1) ν := h1.sub (integrable_const _)
    simp only [hS]
    rw [integral_sub h3 h2, integral_sub h1 (integrable_const _),
      integral_div, integral_finsetSum _ fun i _ => (hindicator B hBm i).1,
      integral_finsetSum _ fun i _ => (hindicator U hUm i).1]
    simp only [(hindicator B hBm _).2, (hindicator U hUm _).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ, smul_eq_mul, mul_one, hbdef]
  have hSs : s ≤ ∫ x, S x ∂ν := by
    rw [hSval]
    have h1 : n * μ.real U ≤ n * (1 / (8 * g) * b) := mul_le_mul_of_nonneg_left hu hn0.le
    have h2 : 1 ≤ 3 * (n * b) / (8 * g) := by
      rw [div_le_iff₀ (by positivity)] at hnR
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : n * b / g - n * (1 / (8 * g) * b) - s = 3 * (n * b) / (8 * g) := by
      rw [hs]
      field_simp
      ring
    linarith
  -- the energy
  set E : (Fin n → Plane) → ℝ≥0∞ := fun x =>
    ∑ e ∈ (Finset.univ : Finset (Fin n)).offDiag, pairTerm G ρ (x e.1, x e.2) with hE
  have hpair : ∀ e : Fin n × Fin n, Measurable fun x : Fin n → Plane => (x e.1, x e.2) :=
    fun e => (measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2)
  have hEm : Measurable E :=
    Finset.measurable_sum _ fun e _ => (measurable_pairTerm hGm ρ).comp (hpair e)
  have hEval : ∫⁻ x, E x ∂ν ≤ ENNReal.ofReal ((n : ℝ) ^ 2 * (T / 2)) := by
    have h0 : ∀ e ∈ (Finset.univ : Finset (Fin n)).offDiag,
        Measurable fun x : Fin n → Plane => pairTerm G ρ (x e.1, x e.2) :=
      fun e _ => (measurable_pairTerm hGm ρ).comp (hpair e)
    simp only [hE]
    rw [lintegral_finsetSum _ h0]
    have h1 : ∀ e ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ∫⁻ x, pairTerm G ρ (x e.1, x e.2) ∂ν ≤ ENNReal.ofReal (T / 2) := by
      intro e he
      have h2 := lintegral_map (μ := ν) (measurable_pairTerm hGm ρ) (hpair e)
      rw [map_pair μ (Finset.mem_offDiag.1 he).2.2] at h2
      rw [← h2]
      exact (lintegral_pairTerm_le μ hμ hGm hA hGA hρ.le).trans (ENNReal.ofReal_le_ofReal hρT)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_pow hn0.le, ENNReal.ofReal_natCast]
    have h3 : ((Finset.univ : Finset (Fin n)).offDiag).card ≤ n ^ 2 := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
      exact Nat.sub_le _ _
    exact_mod_cast h3
  -- the inequality for almost all sets of points
  have hae : ∀ᵐ x ∂ν, ENNReal.ofReal (ρ / (π * r) * (2 * s * S x - s ^ 2)) ≤
      (((𝓛 x).family (Finset.univ.image x)).card : ℝ≥0∞) + ENNReal.ofReal ρ * E x := by
    filter_upwards [ae_generalPosition μ hμ (n := n)] with x hx
    have h1 := pointwise_inequality (𝓛 x) (h𝓛 x) hx.2 hr hB Set.inter_subset_left hρ hs0 (U := U)
    rw [card_filter_image hx.1, card_filter_image hx.1] at h1
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    have h0 : ∀ Q : Finset Plane, 0 ≤ energy ρ Q := by
      intro Q
      unfold energy
      exact div_nonneg (Finset.sum_nonneg fun e _ => by positivity) (by norm_num)
    have hc : (0 : ℝ) ≤ ((𝓛 x).family (Finset.univ.image x)).card := Nat.cast_nonneg _
    rw [ENNReal.ofReal_add hc (mul_nonneg hρ.le (h0 _)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul hρ.le]
    refine add_le_add_right (mul_le_mul_right ?_ _) _
    exact energy_le_sum_pairTerm hx.1 fun p hp => mem_of_mem_sdiff_filter hp
  -- integration
  have hfint : Integrable (fun x => ρ / (π * r) * (2 * s * S x - s ^ 2)) ν :=
    ((hSint.const_mul _).sub (integrable_const _)).const_mul _
  have hfval : ρ * ((n : ℝ) ^ 2 * T) ≤ ∫ x, ρ / (π * r) * (2 * s * S x - s ^ 2) ∂ν := by
    rw [integral_const_mul, integral_sub (hSint.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have h1 : s ^ 2 ≤ 2 * s * ∫ x, S x ∂ν - s ^ 2 := by nlinarith
    have h2 : ρ * ((n : ℝ) ^ 2 * T) = ρ / (π * r) * s ^ 2 := by
      rw [hT, hs]
      field_simp
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hfinal : ENNReal.ofReal (ρ * ((n : ℝ) ^ 2 * T)) ≤
      ∫⁻ x, (((𝓛 x).family (Finset.univ.image x)).card : ℝ≥0∞) ∂ν +
        ENNReal.ofReal (ρ * ((n : ℝ) ^ 2 * (T / 2))) := by
    calc ENNReal.ofReal (ρ * ((n : ℝ) ^ 2 * T))
        ≤ ENNReal.ofReal (∫ x, ρ / (π * r) * (2 * s * S x - s ^ 2) ∂ν) :=
          ENNReal.ofReal_le_ofReal hfval
      _ ≤ ∫⁻ x, ENNReal.ofReal (ρ / (π * r) * (2 * s * S x - s ^ 2)) ∂ν := ofReal_integral_le hfint
      _ ≤ ∫⁻ x, ((((𝓛 x).family (Finset.univ.image x)).card : ℝ≥0∞) + ENNReal.ofReal ρ * E x) ∂ν :=
          lintegral_mono_ae hae
      _ = ∫⁻ x, (((𝓛 x).family (Finset.univ.image x)).card : ℝ≥0∞) ∂ν +
            ENNReal.ofReal ρ * ∫⁻ x, E x ∂ν := by
          rw [lintegral_add_right _ (hEm.const_mul _), lintegral_const_mul _ hEm]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul hρ.le]
          exact add_le_add_right (mul_le_mul_right hEval _) _
  have hsplit : ρ * (T / 2) * (n : ℝ) ^ 2 =
      ρ * ((n : ℝ) ^ 2 * T) - ρ * ((n : ℝ) ^ 2 * (T / 2)) := by ring
  rw [hsplit, ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_right.2 hfinal

end Lax363997Proofs
