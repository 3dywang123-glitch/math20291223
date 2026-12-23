import Lax363997.ClosePairs
import Lax363997.Strips
import Lax363997Proofs.Basic
import Lax363997Proofs.RandomDirections

/-!
# The main inequality

We first prove an inequality for a single direction, then we integrate it over all directions. The strips and
the average over all directions are taken from the two lemmas on strips and on random directions.
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.ClosePairs Lax363997.Strips Lax363997.RandomDirections Real MeasureTheory

/-- The projections of a point set in the direction `(cos φ, sin φ)`: the strips are described by the blocks
of points which they contain and by their widths. -/
lemma exists_blocks {P Z : Finset Plane} (hZP : Z ⊆ P) {g : ℕ} (hg : 2 ≤ g) {φ : ℝ}
    (hinj : Set.InjOn (proj φ) P) :
    ∃ (s : ℕ) (I : Finset (Fin s)) (B : Fin s → Finset Plane) (W : Fin s → ℝ),
      P.card / g ≤ I.card + Z.card ∧
      (∀ i ∈ I, B i ⊆ P \ Z) ∧
      (∀ i ∈ I, (B i).card = g) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i ∈ I, ∃ K : Set Plane, Convex ℝ K ∧ (B i : Set Plane) = (P : Set Plane) ∩ K) ∧
      (∀ i ∈ I, ∀ x ∈ B i, ∀ y ∈ B i, |proj φ x - proj φ y| ≤ W i) ∧
      ∑ i ∈ I, W i ≤ diam (P \ Z) := by
  classical
  have hu : ‖direction φ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [direction]
  have hinj' : Set.InjOn (fun p : Plane => inner ℝ p (direction φ)) P := by
    simpa only [inner_direction] using hinj
  obtain ⟨s, a, b, hcard, hab, hdisj, hg', hZ, hsum⟩ :=
    Lax363997.Strips.exists_strips hZP hg hu hinj'
  have hmem : ∀ i, ∀ x ∈ P.filter (· ∈ strip (direction φ) (a i) (b i)),
      a i ≤ proj φ x ∧ proj φ x ≤ b i := by
    intro i x hx
    have h1 := (Finset.mem_filter.1 hx).2
    rw [← inner_direction]
    exact h1
  refine ⟨s, Finset.univ, fun i => P.filter (· ∈ strip (direction φ) (a i) (b i)),
    fun i => b i - a i, ?_, ?_, ?_, ?_, ?_, ?_, hsum⟩
  · rw [Finset.card_univ, Fintype.card_fin]
    exact hcard
  · intro i _ x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_sdiff.2 ⟨h1, fun h3 => hZ i x h3 h2⟩
  · intro i _
    convert hg' i
  · intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.1 (hdisj i j hij) (Finset.mem_filter.1 hxi).2 (Finset.mem_filter.1 hxj).2
  · intro i _
    refine ⟨strip (direction φ) (a i) (b i), ?_, ?_⟩
    · have hlin : IsLinearMap ℝ fun x : Plane => inner ℝ x (direction φ) :=
        ⟨fun x y => inner_add_left _ _ _, fun c x => by simp [real_inner_smul_left]⟩
      exact (convex_Icc (a i) (b i)).is_linear_preimage hlin
    · ext x
      rw [Finset.mem_coe, Finset.mem_filter]
      rfl
  · intro i _ x hx y hy
    obtain ⟨h1, h2⟩ := hmem i x hx
    obtain ⟨h3, h4⟩ := hmem i y hy
    rw [abs_le]
    constructor <;> linarith

/-- The average over all directions, in the form in which it is used. -/
lemma integral_weight_proj_le {p q : Plane} (hpq : p ≠ q) {w : ℝ} (hw : 0 < w) :
    ∫ φ in (0 : ℝ)..(2 * π), weight w |proj φ p - proj φ q| ≤ 2 * π * (π / 8 * (w / dist p q)) := by
  have h := Lax363997.RandomDirections.expectation_le hpq hw
  simp only [inner_sub_direction] at h
  rw [one_div, inv_mul_le_iff₀ two_pi_pos] at h
  exact h

/-- The inequality for the direction `(cos φ, sin φ)`. The pair `e L` realizes the diameter of `L`. -/
lemma direction_inequality {F : Finset Plane → Finset (Finset Plane)} {P Z : Finset Plane}
    {g h : ℕ} (hF : HereditaryOn F P g h) (hZP : Z ⊆ P) (hg : 2 ≤ g) (ρ : ℝ) {w : ℝ} (hw : 0 < w)
    {e : Finset Plane → Plane × Plane}
    (he : ∀ L : Finset Plane, L.Nonempty →
      (e L).1 ∈ L ∧ (e L).2 ∈ L ∧ dist (e L).1 (e L).2 = diam L)
    {φ : ℝ} (hinj : Set.InjOn (proj φ) P) :
    (h : ℝ) * (((P.card / g : ℕ) : ℝ) - Z.card - diam (P \ Z) / w) ≤
      (∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L, weight w |proj φ (e L).1 - proj φ (e L).2|) +
        h * ((∑ x ∈ (P \ Z).offDiag with dist x.1 x.2 ≤ ρ, weight w |proj φ x.1 - proj φ x.2|) / 2) := by
  classical
  obtain ⟨s, I, B, W, hIcard, hBQ, hBcard, hBdisj, hBK, hBW, hWsum⟩ :=
    exists_blocks hZP hg hinj
  have hBP : ∀ i ∈ I, B i ⊆ P := fun i hi => (hBQ i hi).trans Finset.sdiff_subset
  have hFB : ∀ i ∈ I, F (B i) ⊆ F P := fun i hi => by
    obtain ⟨K, hK, hBK⟩ := hBK i hi
    exact hF.hereditary K hK (B i) hBK
  -- the inequality for a single block
  have hblock : ∀ i ∈ I, (h : ℝ) * weight w (W i) ≤
      (∑ L ∈ F (B i) with ρ < diam L, weight w |proj φ (e L).1 - proj φ (e L).2|) +
        h * ((∑ x ∈ (B i).offDiag with dist x.1 x.2 ≤ ρ, weight w |proj φ x.1 - proj φ x.2|) / 2) := by
    intro i hi
    have hbound : ∀ x ∈ B i, ∀ y ∈ B i, weight w (W i) ≤ weight w |proj φ x - proj φ y| :=
      fun x hx y hy => weight_anti hw (hBW i hi x hx y hy)
    have hS1 : 0 ≤ ∑ L ∈ F (B i) with ρ < diam L, weight w |proj φ (e L).1 - proj φ (e L).2| :=
      Finset.sum_nonneg fun _ _ => weight_nonneg _ _
    have hS2 : 0 ≤ ∑ x ∈ (B i).offDiag with dist x.1 x.2 ≤ ρ, weight w |proj φ x.1 - proj φ x.2| :=
      Finset.sum_nonneg fun _ _ => weight_nonneg _ _
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    by_cases hshort : ∃ L ∈ F (B i), diam L ≤ ρ
    · -- a short strip: one pair of points pays for everything
      obtain ⟨L, hL, hLρ⟩ := hshort
      have hLB : L ⊆ B i := hF.subset_of_mem (B i) (hBP i hi) L hL
      have hLcard : 2 ≤ L.card := hF.two_le_card (B i) (hBP i hi) L hL
      obtain ⟨hp, hq, hd⟩ := he L (Finset.card_pos.1 (by omega))
      have hne : (e L).1 ≠ (e L).2 := by
        intro h0
        rw [h0, dist_self] at hd
        exact absurd hd (diam_pos hLcard).ne
      have hsub : ({((e L).1, (e L).2), ((e L).2, (e L).1)} : Finset (Plane × Plane)) ⊆
          (B i).offDiag.filter (fun x => dist x.1 x.2 ≤ ρ) := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hLB hp, hLB hq, hne⟩, hd ▸ hLρ⟩
        · rw [Finset.mem_singleton] at hx
          subst hx
          refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hLB hq, hLB hp, hne.symm⟩, ?_⟩
          show dist (e L).2 (e L).1 ≤ ρ
          rw [dist_comm, hd]
          exact hLρ
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun x => weight w |proj φ x.1 - proj φ x.2|) (fun _ _ _ => weight_nonneg _ _)
      rw [Finset.sum_pair (by
        intro h0
        exact hne (congrArg Prod.fst h0))] at h1
      have h2 := hbound _ (hLB hp) _ (hLB hq)
      have h3 := hbound _ (hLB hq) _ (hLB hp)
      have h4 : weight w (W i) ≤
          (∑ x ∈ (B i).offDiag with dist x.1 x.2 ≤ ρ, weight w |proj φ x.1 - proj φ x.2|) / 2 := by
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hh
      linarith
    · -- all members in the strip have diameter larger than `ρ`
      push Not at hshort
      rw [Finset.filter_true_of_mem hshort]
      have hcard : h ≤ (F (B i)).card := hF.type (B i) (hBP i hi) (hBcard i hi)
      have h1 : ((F (B i)).card : ℝ) * weight w (W i) ≤
          ∑ L ∈ F (B i), weight w |proj φ (e L).1 - proj φ (e L).2| := by
        rw [← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum _ _ _ fun L hL => ?_
        have hLB : L ⊆ B i := hF.subset_of_mem (B i) (hBP i hi) L hL
        have hLcard : 2 ≤ L.card := hF.two_le_card (B i) (hBP i hi) L hL
        obtain ⟨hp, hq, -⟩ := he L (Finset.card_pos.1 (by omega))
        exact hbound _ (hLB hp) _ (hLB hq)
      have h2 : (h : ℝ) * weight w (W i) ≤ ((F (B i)).card : ℝ) * weight w (W i) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (weight_nonneg _ _)
      have h3 := mul_nonneg hh (div_nonneg hS2 (by norm_num : (0 : ℝ) ≤ 2))
      linarith
  -- different blocks have different members and different pairs
  have hsum1 : ∑ i ∈ I, ∑ L ∈ F (B i) with ρ < diam L, weight w |proj φ (e L).1 - proj φ (e L).2| ≤
      ∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L, weight w |proj φ (e L).1 - proj φ (e L).2| := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => weight_nonneg _ _
      intro L hL
      obtain ⟨i, hi, hLi⟩ := Finset.mem_biUnion.1 hL
      obtain ⟨hLF, hLρ⟩ := Finset.mem_filter.1 hLi
      exact Finset.mem_filter.2 ⟨hFB i hi hLF,
        (hF.subset_of_mem (B i) (hBP i hi) L hLF).trans (hBQ i hi), hLρ⟩
    · intro i hi j hj hij
      refine Finset.disjoint_left.2 fun L hLi hLj => ?_
      have hLi' := (Finset.mem_filter.1 hLi).1
      have hLj' := (Finset.mem_filter.1 hLj).1
      have hLcard : 2 ≤ L.card := hF.two_le_card (B i) (hBP i hi) L hLi'
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
      exact Finset.disjoint_left.1 (hBdisj i hi j hj hij)
        (hF.subset_of_mem (B i) (hBP i hi) L hLi' hx)
        (hF.subset_of_mem (B j) (hBP j hj) L hLj' hx)
  have hsum2 : ∑ i ∈ I, ∑ x ∈ (B i).offDiag with dist x.1 x.2 ≤ ρ, weight w |proj φ x.1 - proj φ x.2| ≤
      ∑ x ∈ (P \ Z).offDiag with dist x.1 x.2 ≤ ρ, weight w |proj φ x.1 - proj φ x.2| := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => weight_nonneg _ _
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨hxB, hxρ⟩ := Finset.mem_filter.1 hxi
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hxB
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hBQ i hi h1, hBQ i hi h2, h3⟩, hxρ⟩
    · intro i hi j hj hij
      refine Finset.disjoint_left.2 fun x hxi hxj => ?_
      have h1 := (Finset.mem_offDiag.1 (Finset.mem_filter.1 hxi).1).1
      have h2 := (Finset.mem_offDiag.1 (Finset.mem_filter.1 hxj).1).1
      exact Finset.disjoint_left.1 (hBdisj i hi j hj hij) h1 h2
  -- the sum of the weights of the widths
  have hsum3 : ((P.card / g : ℕ) : ℝ) - Z.card - diam (P \ Z) / w ≤ ∑ i ∈ I, weight w (W i) := by
    have h1 : ∑ i ∈ I, (1 - W i / w) ≤ ∑ i ∈ I, weight w (W i) :=
      Finset.sum_le_sum fun i _ => le_weight w (W i)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : (∑ i ∈ I, W i) / w ≤ diam (P \ Z) / w := div_le_div_of_nonneg_right hWsum hw.le
    have h3 : ((P.card / g : ℕ) : ℝ) ≤ I.card + Z.card := by exact_mod_cast hIcard
    linarith
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  calc (h : ℝ) * (((P.card / g : ℕ) : ℝ) - Z.card - diam (P \ Z) / w)
      ≤ h * ∑ i ∈ I, weight w (W i) := mul_le_mul_of_nonneg_left hsum3 hh
    _ = ∑ i ∈ I, h * weight w (W i) := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ I, ((∑ L ∈ F (B i) with ρ < diam L, weight w |proj φ (e L).1 - proj φ (e L).2|) +
        h * ((∑ x ∈ (B i).offDiag with dist x.1 x.2 ≤ ρ, weight w |proj φ x.1 - proj φ x.2|) / 2)) :=
        Finset.sum_le_sum hblock
    _ = (∑ i ∈ I, ∑ L ∈ F (B i) with ρ < diam L, weight w |proj φ (e L).1 - proj φ (e L).2|) +
        h * ((∑ i ∈ I, ∑ x ∈ (B i).offDiag with dist x.1 x.2 ≤ ρ,
          weight w |proj φ x.1 - proj φ x.2|) / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ _ := by
        refine add_le_add hsum1 (mul_le_mul_of_nonneg_left ?_ hh)
        exact div_le_div_of_nonneg_right hsum2 (by norm_num)

/-- For almost all directions the points of `P` have different projections. -/
lemma ae_injOn_proj (P : Finset Plane) : ∀ᵐ φ : ℝ, Set.InjOn (proj φ) P := by
  classical
  have h1 : ∀ x ∈ P.offDiag, ∀ᵐ φ : ℝ, proj φ x.1 ≠ proj φ x.2 := by
    rintro ⟨p, q⟩ hpq
    have hne : p ≠ q := (Finset.mem_offDiag.1 hpq).2.2
    obtain ⟨β, hβ⟩ := exists_angle p q
    have hcount : {φ : ℝ | proj φ p = proj φ q}.Countable := by
      refine (Set.countable_range fun k : ℤ => β - k * π).mono ?_
      intro φ hφ
      have h0 : dist p q * sin (β - φ) = 0 := by
        rw [← hβ]
        exact sub_eq_zero.2 hφ
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1
        ((mul_eq_zero.1 h0).resolve_left (dist_pos.2 hne).ne')
      exact ⟨k, by simp only; linarith⟩
    exact hcount.ae_notMem volume
  filter_upwards [(Filter.eventually_all_finset P.offDiag).2 h1] with φ hφ p hp q hq hpq
  by_contra hne
  exact hφ (p, q) (Finset.mem_offDiag.2 ⟨hp, hq, hne⟩) hpq

/-- The main inequality. For `Z = ∅` and `ρ = 0` it is the weighted inequality, and the bound for the number
of members of large diameter follows from it because `diam L > ρ` for all members in the sum. -/
theorem main_inequality {F : Finset Plane → Finset (Finset Plane)} {P Z : Finset Plane}
    {g h : ℕ} (hF : HereditaryOn F P g h) (hg : 2 ≤ g) (hZP : Z ⊆ P)
    (hZ : Z.card < P.card / g) (ρ : ℝ) :
    2 * h / π * (((P.card / g : ℕ) : ℝ) - Z.card) ^ 2 ≤
      (∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L, diam (P \ Z) / diam L) +
        h * (diam (P \ Z) * energy ρ (P \ Z)) := by
  classical
  set D := diam (P \ Z) with hD
  set s : ℝ := ((P.card / g : ℕ) : ℝ) - Z.card with hs
  have hspos : 0 < s := by
    rw [hs, sub_pos]
    exact_mod_cast hZ
  have hQcard : 2 ≤ (P \ Z).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hZP
    have h2 : P.card / g * 2 ≤ P.card :=
      (Nat.mul_le_mul_left _ hg).trans (Nat.div_mul_le_self _ _)
    omega
  have hDpos : 0 < D := diam_pos hQcard
  -- the width
  set w : ℝ := 2 * D / s with hwdef
  have hw : 0 < w := by positivity
  -- a pair of points of maximal distance for every set
  have hex : ∀ L : Finset Plane, ∃ e : Plane × Plane, L.Nonempty →
      e.1 ∈ L ∧ e.2 ∈ L ∧ dist e.1 e.2 = diam L := by
    intro L
    by_cases hL : L.Nonempty
    · obtain ⟨p, hp, q, hq, hpq⟩ := exists_dist_eq_diam hL
      exact ⟨(p, q), fun _ => ⟨hp, hq, hpq⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hL⟩
  choose e he using hex
  -- continuity of the summands
  have hcont : ∀ p q : Plane, Continuous fun φ => weight w |proj φ p - proj φ q| := fun p q =>
    (continuous_weight w).comp ((continuous_proj p).sub (continuous_proj q)).abs
  have hint : ∀ p q : Plane, IntervalIntegrable (fun φ => weight w |proj φ p - proj φ q|)
      volume 0 (2 * π) := fun p q => (hcont p q).intervalIntegrable _ _
  have hc1 : Continuous fun φ => ∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L,
      weight w |proj φ (e L).1 - proj φ (e L).2| :=
    continuous_finsetSum _ fun L _ => hcont _ _
  have hc2 : Continuous fun φ => (h : ℝ) * ((∑ x ∈ (P \ Z).offDiag with dist x.1 x.2 ≤ ρ,
      weight w |proj φ x.1 - proj φ x.2|) / 2) :=
    continuous_const.mul ((continuous_finsetSum _ fun x _ => hcont _ _).div_const 2)
  -- integrate over all directions
  have hmono : ∫ _ in (0 : ℝ)..(2 * π), (h : ℝ) * (s - D / w) ≤
      ∫ φ in (0 : ℝ)..(2 * π), ((∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L,
        weight w |proj φ (e L).1 - proj φ (e L).2|) +
        h * ((∑ x ∈ (P \ Z).offDiag with dist x.1 x.2 ≤ ρ,
          weight w |proj φ x.1 - proj φ x.2|) / 2)) := by
    refine intervalIntegral.integral_mono_ae two_pi_pos.le intervalIntegrable_const
      ((hc1.add hc2).intervalIntegrable _ _) ?_
    filter_upwards [ae_injOn_proj P] with φ hφ
    exact direction_inequality hF hZP hg ρ hw he hφ
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun L _ => hint _ _,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum fun x _ => hint _ _] at hmono
  -- estimate of the integrals
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hI1 : ∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L,
      ∫ φ in (0 : ℝ)..(2 * π), weight w |proj φ (e L).1 - proj φ (e L).2| ≤
      ∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L, 2 * π * (π / 8 * (w / diam L)) := by
    refine Finset.sum_le_sum fun L hL => ?_
    have hLcard : 2 ≤ L.card := hF.two_le_card P subset_rfl L (Finset.mem_filter.1 hL).1
    obtain ⟨-, -, hd⟩ := he L (Finset.card_pos.1 (by omega))
    have hne : (e L).1 ≠ (e L).2 := by
      intro h0
      rw [h0, dist_self] at hd
      exact absurd hd (diam_pos hLcard).ne
    rw [← hd]
    exact integral_weight_proj_le hne hw
  have hI2 : ∑ x ∈ (P \ Z).offDiag with dist x.1 x.2 ≤ ρ,
      ∫ φ in (0 : ℝ)..(2 * π), weight w |proj φ x.1 - proj φ x.2| ≤
      ∑ x ∈ (P \ Z).offDiag with dist x.1 x.2 ≤ ρ, 2 * π * (π / 8 * (w / dist x.1 x.2)) := by
    refine Finset.sum_le_sum fun x hx => ?_
    exact integral_weight_proj_le (Finset.mem_offDiag.1 (Finset.mem_filter.1 hx).1).2.2 hw
  have hE1 : ∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L, 2 * π * (π / 8 * (w / diam L)) =
      2 * π * (π / 8) * w / D * ∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L, D / diam L := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    field_simp
  have hE2 : (∑ x ∈ (P \ Z).offDiag with dist x.1 x.2 ≤ ρ, 2 * π * (π / 8 * (w / dist x.1 x.2))) / 2 =
      2 * π * (π / 8) * w * energy ρ (P \ Z) := by
    unfold energy
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hfinal : 2 * π * (h * (s - D / w)) ≤
      2 * π * (π / 8) * w / D * (∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L, D / diam L) +
        h * (2 * π * (π / 8) * w * energy ρ (P \ Z)) := by
    refine hmono.trans (add_le_add (hI1.trans_eq hE1) (mul_le_mul_of_nonneg_left ?_ hh))
    rw [← hE2]
    exact div_le_div_of_nonneg_right hI2 (by norm_num)
  -- insert `w = 2 * D / s`
  have hDw : D / w = s / 2 := by
    rw [hwdef]
    field_simp
  have hwD : w / D = 2 / s := by
    rw [hwdef]
    field_simp
  have hw' : w = 2 / s * D := by
    rw [hwdef]
    ring
  set A := ∑ L ∈ F P with L ⊆ P \ Z ∧ ρ < diam L, D / diam L with hA
  set E := energy ρ (P \ Z) with hE
  have h1 : 2 * π * (π / 8) * w / D * A = π ^ 2 / (2 * s) * A := by
    rw [mul_div_assoc, hwD]
    field_simp
    ring
  have h2 : (h : ℝ) * (2 * π * (π / 8) * w * E) = π ^ 2 / (2 * s) * (h * (D * E)) := by
    rw [hw']
    field_simp
    ring
  rw [hDw, h1, h2, ← mul_add] at hfinal
  have h3 : 2 * h / π * s ^ 2 = 2 * s / π ^ 2 * (2 * π * (h * (s - s / 2))) := by
    field_simp
    ring
  have h4 : 2 * s / π ^ 2 * (π ^ 2 / (2 * s) * (A + h * (D * E))) = A + h * (D * E) := by
    field_simp
  rw [h3, ← h4]
  exact mul_le_mul_of_nonneg_left hfinal (by positivity)

end Lax363997Proofs
