import Spread.Theorem1

/-!
# Further consequences

Corollary 10, Proposition 11 and Proposition 13 of the paper.
-/

open Real MeasureTheory

namespace Spread

/-! ### Dense sets and Corollary 10 -/

/-- Every existence theorem gives a quadratic lower bound for dense sets: an `α`-dense set of
`n ≥ g` points contains at least `ε n²` members of a hereditary pattern of type `(g, h)`,
where `ε > 0` depends only on `g` and `α`. -/
theorem card_ge_of_dense (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h) {α : ℝ}
    {P : Finset Plane} (hP : GeneralPosition P) (hgP : g ≤ P.card)
    (hα : spread P ≤ α * √P.card) :
    1 / (4 * π ^ 2 * (2 * g) ^ 4 * (α ^ 2 + 1)) * (P.card : ℝ) ^ 2 ≤ (𝓛.family P).card := by
  have hg : 2 ≤ g := h𝓛.1
  have hcard : 2 ≤ P.card := hg.trans hgP
  have hn : (0 : ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hgR : (0 : ℝ) < 2 * g := by exact_mod_cast (by omega : 0 < 2 * g)
  have hΔ : 0 < spread P := div_pos (diam_pos hcard) (minDist_pos hcard)
  have hm : 1 ≤ P.card / g := (Nat.one_le_div_iff (by omega)).2 hgP
  have hnm : P.card ≤ 2 * g * (P.card / g) := by
    have h1 := Nat.div_add_mod P.card g
    have h2 := Nat.mod_lt P.card (by omega : g > 0)
    have h3 : g * 1 ≤ g * (P.card / g) := Nat.mul_le_mul_left g hm
    calc P.card = g * (P.card / g) + P.card % g := h1.symm
      _ ≤ g * (P.card / g) + g * (P.card / g) := by omega
      _ = 2 * g * (P.card / g) := by ring
  have hnm' : (P.card : ℝ) ≤ 2 * g * ((P.card / g : ℕ) : ℝ) := by exact_mod_cast hnm
  refine (dense_aux hn hgR hnm' hΔ hα).trans (le_trans ?_ (theorem_9 𝓛 h𝓛 hP))
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast h𝓛.2.1
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact le_mul_of_one_le_left (by positivity) hh

open Classical in
/-- Monochromatic polygons. Here `R T A` means that `A` is the interior of a polygon with vertex
set `T`. The only property of polygons that is used is `hR`: the interior is contained in the
convex hull of the vertices. A set `T` of `r` points of `Q` of the same colour belongs to the
pattern if it is the vertex set of a polygon with at most `s` points of `Q` in its interior. -/
noncomputable def polygons {C : Type*} (χ : Plane → C) (r s : ℕ) (hr : 2 ≤ r)
    (R : Finset Plane → Set Plane → Prop)
    (hR : ∀ T A, R T A → A ⊆ convexHull ℝ (T : Set Plane)) : HereditaryPattern where
  family Q := Q.powerset.filter fun T => T.card = r ∧ (∀ x ∈ T, ∀ y ∈ T, χ x = χ y) ∧
    ∃ A, R T A ∧ (Q.filter fun p => p ∈ A).card ≤ s
  subset_of_mem Q _ L hL := Finset.mem_powerset.1 (Finset.mem_filter.1 hL).1
  two_le_card Q _ L hL := hr.trans_eq (Finset.mem_filter.1 hL).2.1.symm
  hereditary P _ K hK P' hP' L hL := by
    obtain ⟨hLP', hLcard, hLmono, A, hRA, hAs⟩ := Finset.mem_filter.1 hL
    rw [Finset.mem_powerset] at hLP'
    have hP : ∀ x, x ∈ P' ↔ x ∈ P ∧ x ∈ K := fun x => Set.ext_iff.1 hP' x
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun x hx => ((hP x).1 (hLP' hx)).1,
      hLcard, hLmono, A, hRA, (Finset.card_le_card fun p hp => ?_).trans hAs⟩
    obtain ⟨hpP, hpA⟩ := Finset.mem_filter.1 hp
    have hpK : p ∈ K := convexHull_min (fun x hx => ((hP x).1 (hLP' hx)).2) hK (hR L A hRA hpA)
    exact Finset.mem_filter.2 ⟨(hP p).2 ⟨hpP, hpK⟩, hpA⟩

/-- **Corollary 10.** Suppose that every sufficiently large point set coloured with `c` colours
determines a monochromatic `r`-gon with at most `s` interior points. Then for every `α` there is
an `ε > 0` such that every sufficiently large `α`-dense set of `n` points coloured with `c` colours
determines at least `ε n²` of them. -/
theorem corollary_10 {c r s : ℕ} (hr : 2 ≤ r) (R : Finset Plane → Set Plane → Prop)
    (hR : ∀ T A, R T A → A ⊆ convexHull ℝ (T : Set Plane))
    (hex : ∃ g, ∀ χ : Plane → Fin c, ∀ Q, GeneralPosition Q → g ≤ Q.card →
      ((polygons χ r s hr R hR).family Q).Nonempty) (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ χ : Plane → Fin c, ∀ P, GeneralPosition P → n₀ ≤ P.card →
      spread P ≤ α * √P.card →
        ε * (P.card : ℝ) ^ 2 ≤ ((polygons χ r s hr R hR).family P).card := by
  obtain ⟨g, hg⟩ := hex
  refine ⟨1 / (4 * π ^ 2 * (2 * (g + 2 : ℕ)) ^ 4 * (α ^ 2 + 1)), by positivity, g + 2,
    fun χ P hP hcard hα => ?_⟩
  exact card_ge_of_dense (g := g + 2) (h := 1) (polygons χ r s hr R hR)
    ⟨by omega, le_rfl, fun Q hQ hQc => Finset.card_pos.2 (hg χ Q hQ (by omega))⟩ hP hcard hα

/-- The convex `r`-gons as a special case: `T` is in convex position, and the points of `P` in the
interior are those in the convex hull which are not vertices. -/
lemma convex_polygons (T : Finset Plane) (A : Set Plane)
    (h : ConvexIndependent ℝ (fun p : T => (p : Plane)) ∧
      A = convexHull ℝ (T : Set Plane) \ (T : Set Plane)) :
    A ⊆ convexHull ℝ (T : Set Plane) := h.2 ▸ Set.sdiff_subset

/-! ### Proposition 11: adding points -/

open Classical in
/-- **Proposition 11.** Let `𝓛` be a hereditary pattern of type `(g, h)`, let `P` be a point set
and `K` a convex set. Suppose that `P ∩ K` is the disjoint union of a set `Q` of `N ≥ 4 g` points
with spread `Δ` and a set `Z` of at most `N / (2 g)` points. Then
`|𝓛(P)| ≥ h N³ / (1024 π² g⁴ Δ²)`. -/
theorem proposition_11 (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P Q Z : Finset Plane} (hP : GeneralPosition P) {K : Set Plane} (hK : Convex ℝ K)
    (hPK : ((Q ∪ Z : Finset Plane) : Set Plane) = (P : Set Plane) ∩ K) (hQZ : Disjoint Q Z)
    (hQ : 4 * g ≤ Q.card) (hZ : (Z.card : ℝ) ≤ Q.card / (2 * g)) :
    h * (Q.card : ℝ) ^ 3 / (1024 * π ^ 2 * g ^ 4 * spread Q ^ 2) ≤ (𝓛.family P).card := by
  have hg : 2 ≤ g := h𝓛.1
  have hQcard : 2 ≤ Q.card := by omega
  have hsub : Q ∪ Z ⊆ P := fun x hx => ((Set.ext_iff.1 hPK x).1 hx).1
  have hsdiff : (Q ∪ Z) \ Z = Q := by
    rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hQZ]
  have hgR : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hNR : (0 : ℝ) < Q.card := by exact_mod_cast (by omega : 0 < Q.card)
  have hN4 : 4 * (g : ℝ) ≤ Q.card := by exact_mod_cast hQ
  -- `m - z ≥ N / (4 g)`
  have hm : (Q.card : ℝ) / (4 * g) ≤ (((Q ∪ Z).card / g : ℕ) : ℝ) - Z.card := by
    have h1 : (Q ∪ Z).card = Q.card + Z.card := Finset.card_union_of_disjoint hQZ
    have h2 : (Q ∪ Z).card < g * ((Q ∪ Z).card / g) + g := by
      have h3 := Nat.div_add_mod (Q ∪ Z).card g
      have h4 := Nat.mod_lt (Q ∪ Z).card (by omega : g > 0)
      omega
    have h5 : (Q.card : ℝ) < g * ((((Q ∪ Z).card / g : ℕ) : ℝ) + 1) := by
      have h6 : Q.card < g * ((Q ∪ Z).card / g) + g := by omega
      have h7 : (Q.card : ℝ) < g * (((Q ∪ Z).card / g : ℕ) : ℝ) + g := by exact_mod_cast h6
      linarith
    have h8 : (Q.card : ℝ) / g < (((Q ∪ Z).card / g : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hgR]
      linarith
    have h9 : (1 : ℝ) ≤ Q.card / (4 * g) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h10 : (Q.card : ℝ) / g = 4 * (Q.card / (4 * g)) := by
      field_simp
    have h11 : (Q.card : ℝ) / (2 * g) = 2 * (Q.card / (4 * g)) := by
      field_simp
      ring
    linarith
  have hN0 : (0 : ℝ) < Q.card / (4 * g) := by positivity
  have hZm : Z.card < (Q ∪ Z).card / g := by
    have h1 : (Z.card : ℝ) < (((Q ∪ Z).card / g : ℕ) : ℝ) := by linarith
    exact_mod_cast h1
  have hD : 0 < diam Q := diam_pos hQcard
  have hδ : 0 < minDist Q := minDist_pos hQcard
  have hπ := pi_pos
  -- the choice of `ρ`
  set N : ℝ := (Q.card : ℝ) with hNdef
  set D := diam Q with hDdef
  set δ := minDist Q with hδdef
  set A : ℝ := N ^ 2 / (8 * π * g ^ 2 * D) with hAdef
  have hA : 0 < A := by positivity
  set ρ : ℝ := A * δ ^ 2 / (8 * N) with hρdef
  have hρ : 0 < ρ := by positivity
  have h5 := theorem_5 𝓛 h𝓛 (hP.subset hsub) Finset.subset_union_right hZm hρ
  rw [hsdiff] at h5
  have hE := energy_le (Q := Q) hδ (fun p hp q hq hpq => minDist_le_dist hp hq hpq) hρ
  rw [← hNdef] at hE
  rw [← hDdef] at h5
  have h6 : A ≤ 2 * ((((Q ∪ Z).card / g : ℕ) : ℝ) - Z.card) ^ 2 / (π * D) := by
    have h7 : A = 2 * (N / (4 * g)) ^ 2 / (π * D) := by
      rw [hAdef]
      field_simp
      ring
    rw [h7]
    gcongr
  have h8 : 4 * N * ρ / δ ^ 2 = A / 2 := by
    rw [hρdef]
    field_simp
    ring
  have h9 : h * N ^ 3 / (1024 * π ^ 2 * g ^ 4 * spread Q ^ 2) = h * ρ * (A / 2) := by
    unfold spread
    rw [← hDdef, ← hδdef, hρdef, hAdef]
    field_simp
    ring
  rw [h9]
  have h10 : h * ρ * (A / 2) ≤ h * ρ * (2 * ((((Q ∪ Z).card / g : ℕ) : ℝ) - Z.card) ^ 2 / (π * D) -
      energy ρ Q) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [h8] at hE
    linarith
  refine h10.trans (h5.trans ?_)
  have h11 : 𝓛.family (Q ∪ Z) ⊆ 𝓛.family P := 𝓛.hereditary P hP K hK (Q ∪ Z) hPK
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_le_card h11)

/-! ### Proposition 13: sets with few holes -/

lemma weight_le_one {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : 0 ≤ x) : weight w x ≤ 1 := by
  unfold weight
  exact max_le (by linarith [div_nonneg hx hw.le]) zero_le_one

/-- The inequality for one direction in the proof of Proposition 13. The assumption `ht` says that
among the members of diameter at most `ρ` there are at most `t` pairwise disjoint ones. -/
lemma direction_inequality_few {F : Finset Plane → Finset (Finset Plane)} {P : Finset Plane}
    {g : ℕ} (hF : HereditaryOn F P g 1) (hg : 1 ≤ g) {ρ w : ℝ} (hw : 0 < w)
    {e : Finset Plane → Plane × Plane}
    (he : ∀ L : Finset Plane, L.Nonempty →
      (e L).1 ∈ L ∧ (e L).2 ∈ L ∧ dist (e L).1 (e L).2 = diam L)
    {t : ℕ} (ht : ∀ S ⊆ F P, (S : Set (Finset Plane)).PairwiseDisjoint id →
      (∀ L ∈ S, diam L ≤ ρ) → S.card ≤ t)
    {f : Plane → ℝ} (hlin : IsLinearMap ℝ f) (hf : ∀ x y, |f x - f y| ≤ dist x y)
    (hinj : Set.InjOn f P) :
    ((P.card / g : ℕ) : ℝ) - diam P / w - t ≤
      ∑ L ∈ F P with ρ < diam L, weight w |f (e L).1 - f (e L).2| := by
  classical
  obtain ⟨I, B, W, hIcard, hBQ, hBcard, hBdisj, hBK, hBW, hWsum⟩ :=
    exists_blocks (Z := ∅) hg hlin hf hinj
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
      ∑ T ∈ F P with ρ < diam T, weight w |f (e T).1 - f (e T).2| := by
    calc ∑ i ∈ I with ¬ diam (L i) ≤ ρ, weight w (W i)
        ≤ ∑ i ∈ I with ¬ diam (L i) ≤ ρ, weight w |f (e (L i)).1 - f (e (L i)).2| := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := (Finset.mem_filter.1 hi).1
          obtain ⟨hp, hq, -⟩ := he (L i) (hLne i hi')
          exact weight_anti hw (hBW i hi' _ (hLB i hi' hp) _ (hLB i hi' hq))
      _ = ∑ T ∈ (I.filter fun i => ¬ diam (L i) ≤ ρ).image L,
          weight w |f (e T).1 - f (e T).2| := by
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

/-- **Proposition 13.** Let `𝓛` be a hereditary pattern of type `(g, 1)`, let `P` be a set of
`n ≥ g` points, `m = ⌊n / g⌋` and `X = |𝓛(P)|`. Then `𝓛(P)` contains at least `m / 2` pairwise
disjoint sets of diameter at most `2 π X diam P / m²`. -/
theorem proposition_13 (𝓛 : HereditaryPattern) {g : ℕ} (h𝓛 : 𝓛.IsOfType g 1)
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
    have h2 := theorem_4 𝓛 h𝓛 hP
    rw [h1, Finset.sum_empty] at h2
    have h3 : (0 : ℝ) < ((P.card / g : ℕ) : ℝ) := by exact_mod_cast hm
    have h4 : 0 < 2 * ((1 : ℕ) : ℝ) / π * ((P.card / g : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  have hF := h𝓛.hereditaryOn hP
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
  have hmono : ∫ _ in (0 : ℝ)..π, ((m : ℝ) - D / w - (((m - 1) / 2 : ℕ) : ℝ)) ≤
      ∫ φ in (0 : ℝ)..π, ∑ L ∈ 𝓛.family P with ρ < diam L,
        weight w |proj φ (e L).1 - proj φ (e L).2| := by
    refine intervalIntegral.integral_mono_ae pi_pos.le intervalIntegrable_const
      (hc1.intervalIntegrable _ _) ?_
    filter_upwards [ae_injOn_proj P] with φ hφ
    exact direction_inequality_few hF (by omega) hw he ht (isLinearMap_proj φ)
      (abs_proj_sub_le φ) hφ
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_finsetSum fun L _ => (hcont _ _).intervalIntegrable _ _] at hmono
  have hI : ∑ L ∈ 𝓛.family P with ρ < diam L,
      ∫ φ in (0 : ℝ)..π, weight w |proj φ (e L).1 - proj φ (e L).2| ≤
      X * (π * (π / 8 * (w / ρ))) := by
    calc _ ≤ ∑ L ∈ 𝓛.family P with ρ < diam L, π * (π / 8 * (w / ρ)) := by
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
      _ = (((𝓛.family P).filter fun L => ρ < diam L).card : ℝ) * (π * (π / 8 * (w / ρ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * (π * (π / 8 * (w / ρ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hXdef]
          exact_mod_cast Finset.card_filter_le _ _
  have h1 : X * (π * (π / 8 * (w / ρ))) = π * (m / 4) := by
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
  have h6 : π * ((m : ℝ) - D / w - (((m - 1) / 2 : ℕ) : ℝ)) ≤ π * (m / 4) := by
    rw [← h1]
    exact hmono.trans hI
  have h7 := le_of_mul_le_mul_left h6 hπ
  rw [h2] at h7
  linarith

end Spread
