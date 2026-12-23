import Spread.Main

/-!
# The patterns used in the paper

This file shows that the definition of a hereditary pattern covers the two cases which are used
in the paper: `k`-holes, and monochromatic sets whose convex hull contains few other points.
It also contains an example without any further assumption: empty triangles.
-/

open Real

namespace Spread

/-! ### Tests of the definitions -/

/-- The diameter of a set of two points is their distance. -/
lemma diam_pair (p q : Plane) : diam {p, q} = dist p q := by
  unfold diam
  rw [Finset.coe_pair, Metric.diam_pair]

/-- For a set of two points at distance at most `ρ` the sum `E_ρ` has the single term
`1 / |pq|`. So the pair is counted once. -/
lemma energy_pair {p q : Plane} (hpq : p ≠ q) {ρ : ℝ} (hρ : dist p q ≤ ρ) :
    energy ρ {p, q} = 1 / dist p q := by
  classical
  have h1 : (({p, q} : Finset Plane).offDiag.filter fun e => dist e.1 e.2 ≤ ρ) =
      {(p, q), (q, p)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | rfl, rfl | rfl, h⟩, -⟩
      · exact absurd rfl h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr rfl, hpq⟩, hρ⟩
      · exact ⟨⟨Or.inr rfl, Or.inl rfl, hpq.symm⟩, by rwa [dist_comm]⟩
  have h2 : (p, q) ≠ (q, p) := fun h => hpq (congrArg Prod.fst h)
  unfold energy
  rw [h1, Finset.sum_pair h2, dist_comm q p]
  ring

/-- `minDist Q` is the distance of two different points of `Q`. By `minDist_le_dist` no other
distance is smaller. -/
lemma exists_dist_eq_minDist {Q : Finset Plane} (hQ : 2 ≤ Q.card) :
    ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ dist p q = minDist Q := by
  obtain ⟨p, hp, q, hq, hne, h⟩ := Set.Finite.infsep_exists_of_nontrivial Q.finite_toSet
    (Finset.one_lt_card_iff_nontrivial.1 hQ)
  exact ⟨p, hp, q, hq, hne, h.symm⟩

/-- The spread of a set of two points is `1`. -/
lemma spread_pair {p q : Plane} (hpq : p ≠ q) : spread {p, q} = 1 := by
  unfold spread minDist
  rw [diam_pair, Finset.coe_pair, Set.infsep_pair, div_self (dist_pos.2 hpq).ne']

/-! ### Holes -/

open Classical in
/-- The `k`-holes form a hereditary pattern, because the convex hull of a subset of `P ∩ K`
is contained in `K`. -/
noncomputable def holes (k : ℕ) (hk : 2 ≤ k) : HereditaryPattern where
  family Q := Q.powerset.filter (IsHole k Q)
  subset_of_mem Q _ L hL := (Finset.mem_filter.1 hL).2.1
  two_le_card Q _ L hL := hk.trans_eq (Finset.mem_filter.1 hL).2.2.1.symm
  hereditary P _ K hK P' hP' L hL := by
    obtain ⟨hLP', hLcard, hLconv, hLempty⟩ := (Finset.mem_filter.1 hL).2
    have hP : ∀ x, x ∈ P' ↔ x ∈ P ∧ x ∈ K := fun x => Set.ext_iff.1 hP' x
    have hLP : L ⊆ P := fun x hx => ((hP x).1 (hLP' hx)).1
    refine Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 hLP, hLP, hLcard, hLconv, fun p hp hpL => ?_⟩
    have hpK : p ∈ K := convexHull_min (fun x hx => ((hP x).1 (hLP' hx)).2) hK hpL
    exact hLempty p ((hP p).2 ⟨hp, hpK⟩) hpL

/-- If every point set with `g` points has a `k`-hole, then the `k`-holes are of type `(g, 1)`. -/
lemma holes_isOfType {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g)
    (hex : ∀ Q, GeneralPosition Q → Q.card = g → ∃ H, IsHole k Q H) :
    (holes k hk).IsOfType g 1 := by
  classical
  refine ⟨hg, le_rfl, fun Q hQ hcard => ?_⟩
  obtain ⟨H, hH⟩ := hex Q hQ hcard
  exact Finset.card_pos.2 ⟨H, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hH.1, hH⟩⟩

/-- Theorem 4 for `k`-holes. The assumption `hex` is Harborth's theorem for `k = 5`, `g = 10`,
and the theorem of Heule and Scheucher for `k = 6`, `g = 30`. -/
theorem sum_holes {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g)
    (hex : ∀ Q, GeneralPosition Q → Q.card = g → ∃ H, IsHole k Q H)
    {P : Finset Plane} (hP : GeneralPosition P) :
    2 / π * ((P.card / g : ℕ) : ℝ) ^ 2 ≤ ∑ H ∈ (holes k hk).family P, diam P / diam H := by
  simpa using theorem_4 (holes k hk) (holes_isOfType hk hg hex) hP

/-- Three points in general position are in convex position. -/
lemma GeneralPosition.convexIndependent {Q : Finset Plane} (hQ : GeneralPosition Q)
    (h3 : Q.card = 3) : ConvexIndependent ℝ (fun p : Q => (p : Plane)) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  have h1 : ¬ Collinear ℝ ({a, b, c} : Set Plane) :=
    hQ a (by simp) b (by simp) c (by simp) hab hac hbc
  have h2 : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.2 h1
  have h4 : ConvexIndependent ℝ (fun p : Set.range ![a, b, c] => (p : Plane)) := fun s x hx =>
    (h2.range.mem_affineSpan_iff x s).1 (convexHull_subset_affineSpan _ hx)
  have h3 : Set.range ![a, b, c] = ((({a, b, c} : Finset Plane)) : Set Plane) := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
      Finset.coe_insert, Finset.coe_singleton]
  rw [h3] at h4
  exact h4

/-- A set of three points in general position has exactly one `3`-hole. -/
lemma numHoles_three {P : Finset Plane} (hP : GeneralPosition P) (h3 : P.card = 3) :
    numHoles 3 P = 1 := by
  classical
  refine Finset.card_eq_one.2 ⟨P, Finset.ext fun H => ?_⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hHP, hH3, -⟩
    exact Finset.eq_of_subset_of_card_le hHP (by omega)
  · rintro rfl
    exact ⟨Finset.mem_powerset_self _, subset_rfl, h3, hP.convexIndependent h3, fun _ hp _ => hp⟩

/-- Theorem 4 for empty triangles; here no further assumption is needed. -/
theorem sum_empty_triangles {P : Finset Plane} (hP : GeneralPosition P) :
    2 / π * ((P.card / 3 : ℕ) : ℝ) ^ 2 ≤
      ∑ T ∈ (holes 3 (by norm_num)).family P, diam P / diam T :=
  sum_holes (by norm_num) (by norm_num)
    (fun Q hQ h3 => ⟨Q, subset_rfl, h3, hQ.convexIndependent h3, fun _ hp _ => hp⟩) hP

/-! ### Coloured point sets -/

open Classical in
/-- Coloured point sets: for a colouring `χ` of the plane, the monochromatic `k`-point subsets
of `P` whose convex hull contains at most `s` other points of `P` form a hereditary pattern. -/
noncomputable def monochromatic {C : Type*} (χ : Plane → C) (k s : ℕ) (hk : 2 ≤ k) :
    HereditaryPattern where
  family Q := Q.powerset.filter fun T => T.card = k ∧ (∀ x ∈ T, ∀ y ∈ T, χ x = χ y) ∧
    (Q.filter fun p => p ∈ convexHull ℝ (T : Set Plane) ∧ p ∉ T).card ≤ s
  subset_of_mem Q _ L hL := Finset.mem_powerset.1 (Finset.mem_filter.1 hL).1
  two_le_card Q _ L hL := hk.trans_eq (Finset.mem_filter.1 hL).2.1.symm
  hereditary P _ K hK P' hP' L hL := by
    obtain ⟨hLP', hLcard, hLmono, hLs⟩ := Finset.mem_filter.1 hL
    rw [Finset.mem_powerset] at hLP'
    have hP : ∀ x, x ∈ P' ↔ x ∈ P ∧ x ∈ K := fun x => Set.ext_iff.1 hP' x
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun x hx => ((hP x).1 (hLP' hx)).1,
      hLcard, hLmono, (Finset.card_le_card fun p hp => ?_).trans hLs⟩
    obtain ⟨hpP, hpL, hpn⟩ := Finset.mem_filter.1 hp
    have hpK : p ∈ K := convexHull_min (fun x hx => ((hP x).1 (hLP' hx)).2) hK hpL
    exact Finset.mem_filter.2 ⟨(hP p).2 ⟨hpP, hpK⟩, hpL, hpn⟩

end Spread
