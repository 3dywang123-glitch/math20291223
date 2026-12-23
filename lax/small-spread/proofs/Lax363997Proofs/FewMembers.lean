import Lax363997.FewMembers
import Lax363997.WeightedInequality
import Lax363997Proofs.MainInequality

/-!
# Sets with few holes have many small holes
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Real MeasureTheory

lemma weight_le_one {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : 0 ≤ x) : weight w x ≤ 1 := by
  unfold weight
  exact max_le (by linarith [div_nonneg hx hw.le]) zero_le_one

/-- The inequality for one direction in the proof of Proposition 13. The assumption `ht` says that
among the members of diameter at most `ρ` there are at most `t` pairwise disjoint ones. -/
lemma direction_inequality_few {F : Finset Plane → Finset (Finset Plane)} {P : Finset Plane}
    {g : ℕ} (hF : HereditaryOn F P g 1) (hg : 2 ≤ g) {ρ w : ℝ} (hw : 0 < w)
    {e : Finset Plane → Plane × Plane}
    (he : ∀ L : Finset Plane, L.Nonempty →
      (e L).1 ∈ L ∧ (e L).2 ∈ L ∧ dist (e L).1 (e L).2 = diam L)
    {t : ℕ} (ht : ∀ S ⊆ F P, (S : Set (Finset Plane)).PairwiseDisjoint id →
      (∀ L ∈ S, diam L ≤ ρ) → S.card ≤ t)
    {φ : ℝ} (hinj : Set.InjOn (proj φ) P) :
    ((P.card / g : ℕ) : ℝ) - diam P / w - t ≤
      ∑ L ∈ F P with ρ < diam L, weight w |proj φ (e L).1 - proj φ (e L).2| := by
  classical
  obtain ⟨s, I, B, W, hIcard, hBQ, hBcard, hBdisj, hBK, hBW, hWsum⟩ :=
    exists_blocks (Finset.empty_subset P) hg hinj
  rw [Finset.sdiff_empty] at hBQ hWsum
  rw [Finset.card_empty, Nat.add_zero] at hIcard
  have hFB : ∀ i ∈ I, F (B i) ⊆ F P := fun i hi => by
    obtain ⟨K, hK, hBK⟩ := hBK i hi
    exact hF.hereditary K hK (B i) hBK
  -- one member for every strip
  have hex : ∀ i, ∃ L, i ∈ I → L ∈ F (B i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨L, hL⟩ := Finset.card_pos.1 (hF.type (B i) (hBQ i hi) (hBcard i hi))
      exact ⟨L, fun _ => hL⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose L hL using hex
  have hLB : ∀ i ∈ I, L i ⊆ B i := fun i hi => hF.subset_of_mem (B i) (hBQ i hi) _ (hL i hi)
  have hLcard : ∀ i ∈ I, 2 ≤ (L i).card := fun i hi => hF.two_le_card (B i) (hBQ i hi) _ (hL i hi)
  have hLne : ∀ i ∈ I, (L i).Nonempty := fun i hi => Finset.card_pos.1 (by
    have := hLcard i hi
    omega)
  have hLdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (L i) (L j) := fun i hi j hj hij =>
    (hBdisj i hi j hj hij).mono (hLB i hi) (hLB j hj)
  have hLinj : Set.InjOn L I := by
    intro i hi j hj hij
    by_contra hne
    have h1 := hLdisj i hi j hj hne
    rw [← hij] at h1
    exact (hLne i hi).ne_empty (Finset.disjoint_self_iff_empty _ |>.1 h1)
  -- the short strips
  have hshort : (I.filter fun i => diam (L i) ≤ ρ).card ≤ t := by
    have h1 : ((I.filter fun i => diam (L i) ≤ ρ).image L).card =
        (I.filter fun i => diam (L i) ≤ ρ).card :=
      Finset.card_image_of_injOn (hLinj.mono (by
        intro i hi
        exact (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1))
    rw [← h1]
    refine ht _ ?_ ?_ ?_
    · intro T hT
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hT
      have hi' := (Finset.mem_filter.1 hi).1
      exact hFB i hi' (hL i hi')
    · intro T hT T' hT' hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hT)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hT')
      exact hLdisj i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
        fun h => hne (congrArg L h)
    · intro T hT
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hT
      exact (Finset.mem_filter.1 hi).2
  -- the sum over the strips
  have hW0 : ∀ i ∈ I, 0 ≤ W i := by
    intro i hi
    obtain ⟨x, hx⟩ := hLne i hi
    exact (abs_nonneg _).trans (hBW i hi x (hLB i hi hx) x (hLB i hi hx))
  have hsum : ((P.card / g : ℕ) : ℝ) - diam P / w ≤ ∑ i ∈ I, weight w (W i) := by
    have h1 : ∑ i ∈ I, (1 - W i / w) ≤ ∑ i ∈ I, weight w (W i) :=
      Finset.sum_le_sum fun i _ => le_weight w (W i)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : (∑ i ∈ I, W i) / w ≤ diam P / w := div_le_div_of_nonneg_right hWsum hw.le
    have h3 : ((P.card / g : ℕ) : ℝ) ≤ I.card := by exact_mod_cast hIcard
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun i => diam (L i) ≤ ρ)
    (fun i => weight w (W i))
  have h1 : ∑ i ∈ I with diam (L i) ≤ ρ, weight w (W i) ≤ t := by
    calc ∑ i ∈ I with diam (L i) ≤ ρ, weight w (W i)
        ≤ ∑ i ∈ I with diam (L i) ≤ ρ, (1 : ℝ) := Finset.sum_le_sum fun i hi =>
          weight_le_one hw (hW0 i (Finset.mem_filter.1 hi).1)
      _ = ((I.filter fun i => diam (L i) ≤ ρ).card : ℝ) := by simp
      _ ≤ t := by exact_mod_cast hshort
  have h2 : ∑ i ∈ I with ¬ diam (L i) ≤ ρ, weight w (W i) ≤
      ∑ T ∈ F P with ρ < diam T, weight w |proj φ (e T).1 - proj φ (e T).2| := by
    calc ∑ i ∈ I with ¬ diam (L i) ≤ ρ, weight w (W i)
        ≤ ∑ i ∈ I with ¬ diam (L i) ≤ ρ, weight w |proj φ (e (L i)).1 - proj φ (e (L i)).2| := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := (Finset.mem_filter.1 hi).1
          obtain ⟨hp, hq, -⟩ := he (L i) (hLne i hi')
          exact weight_anti hw (hBW i hi' _ (hLB i hi' hp) _ (hLB i hi' hq))
      _ = ∑ T ∈ (I.filter fun i => ¬ diam (L i) ≤ ρ).image L,
          weight w |proj φ (e T).1 - proj φ (e T).2| := by
          rw [Finset.sum_image]
          intro i hi j hj hij
          exact hLinj (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
            (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1 hij
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => weight_nonneg _ _
          intro T hT
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hT
          obtain ⟨hi', hi''⟩ := Finset.mem_filter.1 hi
          exact Finset.mem_filter.2 ⟨hFB i hi' (hL i hi'), not_le.1 hi''⟩
  linarith

/--
---
conclusion: Lax363997.FewMembers.exists_small_members
---
For a random direction one member is chosen in every strip. If fewer than $m/2$ of these pairwise disjoint sets had
small diameter for almost every direction, the average over all directions would give a contradiction.
-/
theorem FewMembers.exists_small_members (𝓛 : HereditaryPattern) {g : ℕ} (h𝓛 : 𝓛.IsOfType g 1)
    {P : Finset Plane} (hP : GeneralPosition P) (hgP : g ≤ P.card) :
    ∃ S ⊆ 𝓛.family P, (S : Set (Finset Plane)).PairwiseDisjoint id ∧
      ((P.card / g : ℕ) : ℝ) / 2 ≤ S.card ∧
      ∀ L ∈ S, diam L ≤
        2 * π * (𝓛.family P).card * diam P / ((P.card / g : ℕ) : ℝ) ^ 2 := by
  classical
  have hg : 2 ≤ g := h𝓛.1
  have hcard : 2 ≤ P.card := hg.trans hgP
  have hm : 1 ≤ P.card / g := (Nat.one_le_div_iff (by omega)).2 hgP
  have hD : 0 < diam P := diam_pos hcard
  have hπ := pi_pos
  -- there is at least one member
  have hX : 0 < (𝓛.family P).card := by
    by_contra h0
    have h1 : 𝓛.family P = ∅ := Finset.card_eq_zero.1 (by omega)
    have h2 := Lax363997.WeightedInequality.sum_diam_div_diam_ge 𝓛 h𝓛 hP
    rw [h1, Finset.sum_empty] at h2
    have h3 : (0 : ℝ) < ((P.card / g : ℕ) : ℝ) := by exact_mod_cast hm
    have h4 : 0 < 2 * ((1 : ℕ) : ℝ) / π * ((P.card / g : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  have hF := hereditaryOn_of_isOfType h𝓛 hP
  set m : ℕ := P.card / g with hmdef
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hXR : (0 : ℝ) < (𝓛.family P).card := by exact_mod_cast hX
  set X : ℝ := ((𝓛.family P).card : ℝ) with hXdef
  set D := diam P with hDdef
  set ρ : ℝ := 2 * π * X * D / (m : ℝ) ^ 2 with hρdef
  have hρ : 0 < ρ := by positivity
  by_contra hcon
  push Not at hcon
  -- every disjoint family of short members has at most `(m - 1) / 2` elements
  have ht : ∀ S ⊆ 𝓛.family P, (S : Set (Finset Plane)).PairwiseDisjoint id →
      (∀ L ∈ S, diam L ≤ ρ) → S.card ≤ (m - 1) / 2 := by
    intro S hS hSd hSρ
    by_contra hlt
    have h1 : m ≤ 2 * S.card := by omega
    have h2 : (m : ℝ) ≤ 2 * S.card := by exact_mod_cast h1
    obtain ⟨L, hL, hLρ⟩ := hcon S hS hSd (by linarith)
    exact absurd (hSρ L hL) (not_le.2 hLρ)
  set w : ℝ := 4 * D / m with hwdef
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
  have hcont : ∀ p q : Plane, Continuous fun φ => weight w |proj φ p - proj φ q| := fun p q =>
    (continuous_weight w).comp ((continuous_proj p).sub (continuous_proj q)).abs
  have hc1 : Continuous fun φ => ∑ L ∈ 𝓛.family P with ρ < diam L,
      weight w |proj φ (e L).1 - proj φ (e L).2| :=
    continuous_finsetSum _ fun L _ => hcont _ _
  have hmono : ∫ _ in (0 : ℝ)..(2 * π), ((m : ℝ) - D / w - (((m - 1) / 2 : ℕ) : ℝ)) ≤
      ∫ φ in (0 : ℝ)..(2 * π), ∑ L ∈ 𝓛.family P with ρ < diam L,
        weight w |proj φ (e L).1 - proj φ (e L).2| := by
    refine intervalIntegral.integral_mono_ae two_pi_pos.le intervalIntegrable_const
      (hc1.intervalIntegrable _ _) ?_
    filter_upwards [ae_injOn_proj P] with φ hφ
    exact direction_inequality_few hF hg hw he ht hφ
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_finsetSum fun L _ => (hcont _ _).intervalIntegrable _ _] at hmono
  have hI : ∑ L ∈ 𝓛.family P with ρ < diam L,
      ∫ φ in (0 : ℝ)..(2 * π), weight w |proj φ (e L).1 - proj φ (e L).2| ≤
      X * (2 * π * (π / 8 * (w / ρ))) := by
    calc _ ≤ ∑ L ∈ 𝓛.family P with ρ < diam L, 2 * π * (π / 8 * (w / ρ)) := by
          refine Finset.sum_le_sum fun L hL => ?_
          obtain ⟨hLF, hLρ⟩ := Finset.mem_filter.1 hL
          have hLcard : 2 ≤ L.card := hF.two_le_card P subset_rfl L hLF
          obtain ⟨-, -, hd⟩ := he L (Finset.card_pos.1 (by omega))
          have hne : (e L).1 ≠ (e L).2 := by
            intro h0
            rw [h0, dist_self] at hd
            exact absurd hd (diam_pos hLcard).ne
          refine (integral_weight_proj_le hne hw).trans ?_
          rw [hd]
          gcongr
      _ = (((𝓛.family P).filter fun L => ρ < diam L).card : ℝ) * (2 * π * (π / 8 * (w / ρ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * (2 * π * (π / 8 * (w / ρ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hXdef]
          exact_mod_cast Finset.card_filter_le _ _
  have h1 : X * (2 * π * (π / 8 * (w / ρ))) = 2 * π * (m / 4) := by
    rw [hρdef, hwdef]
    field_simp
    ring
  have h2 : D / w = m / 4 := by
    rw [hwdef]
    field_simp
  have h3 : (((m - 1) / 2 : ℕ) : ℝ) ≤ (m - 1) / 2 := by
    have h4 : 2 * ((m - 1) / 2) + 1 ≤ m := by omega
    have h5 : 2 * (((m - 1) / 2 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast h4
    linarith
  have h6 : 2 * π * ((m : ℝ) - D / w - (((m - 1) / 2 : ℕ) : ℝ)) ≤ 2 * π * (m / 4) := by
    rw [← h1]
    exact hmono.trans hI
  have h7 := le_of_mul_le_mul_left h6 two_pi_pos
  rw [h2] at h7
  linarith

end Lax363997Proofs
