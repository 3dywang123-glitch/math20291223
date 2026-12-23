import KHoles.Crude
import KHoles.Cut
import KHoles.Disc
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Dense sets with few holes

This file belongs to the companion paper *Many empty pentagons and hexagons in point sets of small
spread*. It proves the upper bounds of Corollary 2 (a) of that paper: for every
`α > √(2 √3 / π) = 1.05…` and all large `n` there is a set of `n` points in general position with
spread at most `α √n`, with `O(n²)` holes with `k` vertices for every `k`, and with no holes with
more than six vertices.

The set consists of `n` points of a perturbed hexagonal lattice in a disc. The hexagonal lattice is
the image of the square lattice under a linear map, and linear maps preserve holes.
-/

namespace Planar

/-- The diameter of a finite set of points: the largest distance between two of its points. -/
noncomputable def diam (Q : Finset Plane) : ℝ :=
  Metric.diam (Q : Set Plane)

/-- The smallest distance between two different points of a finite set. -/
noncomputable def minDist (Q : Finset Plane) : ℝ :=
  Set.infsep (Q : Set Plane)

/-- The *spread* of a finite set of points: the ratio of the largest and the smallest distance
between two of its points. -/
noncomputable def spread (Q : Finset Plane) : ℝ :=
  diam Q / minDist Q

end Planar

namespace KHoles

open Finset Planar

variable {K L : ℕ} {τ τ' : Signature} {ρ : ℤ × ℤ → Plane}

/-! ### The linear map -/

/-- The linear map which takes the square lattice to the hexagonal lattice. -/
noncomputable def hexT : Plane →ₗ[ℝ] Plane where
  toFun p := !₂[p 0 + p 1 / 2, √3 / 2 * p 1]
  map_add' p q := by refine plane_ext ?_ ?_ <;> simp <;> ring
  map_smul' c p := by refine plane_ext ?_ ?_ <;> simp <;> ring

theorem hexT_zero (p : Plane) : hexT p 0 = p 0 + p 1 / 2 := by simp [hexT]

theorem hexT_one (p : Plane) : hexT p 1 = √3 / 2 * p 1 := by simp [hexT]

theorem cr_hexT (A B C : Plane) : cr (hexT A) (hexT B) (hexT C) = √3 / 2 * cr A B C := by
  simp only [cr, hexT_zero, hexT_one]; ring

theorem hexT_inj : Function.Injective hexT := fun A B h => by
  have h1 : A 1 = B 1 := by
    have := congrArg (fun p : Plane => p 1) h
    simp only [hexT_one] at this
    exact mul_left_cancel₀ (by positivity) this
  have h0 : A 0 = B 0 := by
    have := congrArg (fun p : Plane => p 0) h
    simp only [hexT_zero, h1] at this
    linarith
  exact plane_ext h0 h1

theorem dist_hexT (A B : Plane) : dist (hexT A) (hexT B) ^ 2 =
    (A 0 - B 0) ^ 2 + (A 0 - B 0) * (A 1 - B 1) + (A 1 - B 1) ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs, hexT_zero, hexT_zero, hexT_one, hexT_one]
  linear_combination ((A 1 - B 1) ^ 2 / 4) * h3

theorem gp_hexT (h : Pert K L τ τ' ρ) : GeneralPosition ((grid K L).image (hexT ∘ ρ)) := by
  intro a ha b hb c hc h1 h2 h3 hcol
  obtain ⟨A, hA, rfl⟩ := mem_image.1 ha
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hb
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hc
  have h4 := cr_eq_zero hcol
  simp only [Function.comp_apply] at h4
  rw [cr_hexT] at h4
  exact h.ne_zero hA hB hC (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
    (fun e => h3 (by rw [e])) ((mul_eq_zero.1 h4).resolve_left (by positivity))

theorem hls_hexT (K L : ℕ) (ρ : ℤ × ℤ → Plane) (k : ℕ) :
    hls K L (hexT ∘ ρ) k = hls K L ρ k := by
  have e : ∀ (q : ℤ × ℤ) (S : Set (ℤ × ℤ)),
      (hexT ∘ ρ) q ∈ convexHull ℝ ((hexT ∘ ρ) '' S) ↔ ρ q ∈ convexHull ℝ (ρ '' S) := by
    intro q S
    rw [Set.image_comp, ← LinearMap.image_convexHull, Function.comp_apply, hexT_inj.mem_set_image]
  ext S
  rw [mem_hls, mem_hls]
  unfold Hl
  simp only [e]

theorem numHoles_hexT (h : Pert K L τ τ' ρ) (k : ℕ) :
    numHoles k ((grid K L).image (hexT ∘ ρ)) ≤ (hls K L ρ k).card := by
  rw [← hls_hexT]
  exact numHoles_le_of_injOn (fun _ ha _ hb hab => h.inj ha hb (hexT_inj hab)) k

open Classical in
/-- The part of a set in a convex set has no new holes. -/
theorem numHoles_filter {C : Set Plane} (hC : Convex ℝ C) (k : ℕ) (P : Finset Plane) :
    numHoles k (P.filter (· ∈ C)) ≤ numHoles k P := by
  unfold numHoles
  refine card_le_card fun H hH => ?_
  obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hH
  have h5 : H ⊆ P := h1.trans (filter_subset _ _)
  refine mem_filter.2 ⟨mem_powerset.2 h5, h5, h2, h3,
    fun p hp hpH => h4 p (mem_filter.2 ⟨hp, ?_⟩) hpH⟩
  exact convexHull_min (fun x hx => (mem_filter.1 (h1 (mem_coe.1 hx))).2) hC hpH

/-! ### Distances -/

/-- A lattice point as a point of the plane. -/
noncomputable def lp (A : ℤ × ℤ) : Plane := !₂[(A.1 : ℝ), (A.2 : ℝ)]

theorem lp_zero (A : ℤ × ℤ) : lp A 0 = A.1 := by simp [lp]

theorem lp_one (A : ℤ × ℤ) : lp A 1 = A.2 := by simp [lp]

theorem one_le_dist {A B : ℤ × ℤ} (h : A ≠ B) : 1 ≤ dist (hexT (lp A)) (hexT (lp B)) := by
  have h1 : (1 : ℤ) ≤ (A.1 - B.1) ^ 2 + (A.1 - B.1) * (A.2 - B.2) + (A.2 - B.2) ^ 2 := by
    by_contra h0
    have h2 : A.2 - B.2 = 0 := by
      have : (A.2 - B.2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * (A.1 - B.1) + (A.2 - B.2))]
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    have h3 : A.1 - B.1 = 0 := by
      have : (A.1 - B.1) ^ 2 ≤ 0 := by rw [h2] at h0; linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    exact h (Prod.ext (by omega) (by omega))
  have h2 : (1 : ℝ) ^ 2 ≤ dist (hexT (lp A)) (hexT (lp B)) ^ 2 := by
    rw [dist_hexT, lp_zero, lp_zero, lp_one, lp_one, one_pow]
    exact_mod_cast h1
  exact (pow_le_pow_iff_left₀ zero_le_one dist_nonneg two_ne_zero).1 h2

theorem dist_near {η : ℝ} (hη : 0 < η) {p : Plane} {A : ℤ × ℤ} (h0 : |p 0 - A.1| < η)
    (h1 : |p 1 - A.2| < η) : dist (hexT p) (hexT (lp A)) ≤ 2 * η := by
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [dist_hexT, lp_zero, lp_one]
  obtain ⟨a1, a2⟩ := abs_lt.1 h0
  obtain ⟨b1, b2⟩ := abs_lt.1 h1
  nlinarith [sq_nonneg ((p 0 - A.1) - (p 1 - A.2))]

/-! ### The points in a disc -/

theorem dense_step {n m : ℕ} {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (hη' : 4 * η < 1)
    (hm : 2 * r ≤ m) (hn : (n : ℝ) ≤ 2 * Real.pi / √3 * r ^ 2 - 6 * r - 3) (h2 : 2 ≤ n) {C : ℝ}
    (hC : ∀ ρ, Pert (2 * m + 1) (2 * m + 1) τ τ' ρ → ∀ k, 3 ≤ k →
      ((hls (2 * m + 1) (2 * m + 1) ρ k).card : ℝ) ≤ C) :
    ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n ∧
      spread P ≤ (2 * r + 4 * η) / (1 - 4 * η) ∧
      (∀ k, 3 ≤ k → (numHoles k P : ℝ) ≤ C) ∧ ∀ k, 7 ≤ k → numHoles k P = 0 := by
  classical
  obtain ⟨ρ, hp, near⟩ := exists_pert_small (2 * m + 1) (2 * m + 1) τ τ' hη
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (grid (2 * m + 1) (2 * m + 1)).image (hexT ∘ ρ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = hexT (lp ((m : ℤ), (m : ℤ))) := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀⟩ : ∃ P₀, P₀ = Q.filter (· ∈ Metric.ball c (r + 2 * η)) := ⟨_, rfl⟩
  have gpQ : GeneralPosition Q := hQ ▸ gp_hexT hp
  have gp : GeneralPosition P₀ := gpQ.subset (hP₀ ▸ filter_subset _ _)
  have ho : ∀ k, numHoles k P₀ ≤ (hls (2 * m + 1) (2 * m + 1) ρ k).card := fun k => by
    refine le_trans ?_ (numHoles_hexT hp k)
    rw [hP₀, ← hQ]
    exact numHoles_filter (convex_ball _ _) k Q
  have near' : ∀ A ∈ grid (2 * m + 1) (2 * m + 1), dist (hexT (ρ A)) (hexT (lp A)) ≤ 2 * η :=
    fun A hA => dist_near hη (near A hA).1 (near A hA).2
  have cardP : (n : ℝ) ≤ P₀.card := by
    refine hn.trans ((hex_count hr hm).trans ?_)
    norm_cast
    have gr : ∀ z ∈ (Icc (-(m : ℤ)) m) ×ˢ (Icc (-(m : ℤ)) m),
        ((z.1 + m, z.2 + m) : ℤ × ℤ) ∈ grid (2 * m + 1) (2 * m + 1) := fun z hz => by
      obtain ⟨h3, h4⟩ := mem_product.1 hz
      rw [mem_Icc] at h3 h4
      rw [mem_grid]
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
    refine card_le_card_of_injOn (fun z => hexT (ρ (z.1 + m, z.2 + m))) (fun z hz => ?_) ?_
    · obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hz)
      have h5 := gr z h3
      rw [hP₀]
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
      · rw [hQ]; exact mem_image.2 ⟨_, h5, rfl⟩
      · rw [Metric.mem_ball]
        have h6 : dist (hexT (lp (z.1 + m, z.2 + m))) c < r := by
          refine (pow_lt_pow_iff_left₀ dist_nonneg hr.le two_ne_zero).1 ?_
          rw [hc, dist_hexT, lp_zero, lp_zero, lp_one, lp_one]
          refine lt_of_eq_of_lt ?_ h4
          unfold hexq; push_cast; ring
        have h7 := dist_triangle (hexT (ρ (z.1 + m, z.2 + m))) (hexT (lp (z.1 + m, z.2 + m))) c
        have h8 := near' _ h5
        linarith
    · intro z hz w hw h
      have h3 := hp.inj (gr z (mem_filter.1 (mem_coe.1 hz)).1) (gr w (mem_filter.1 (mem_coe.1 hw)).1)
        (hexT_inj h)
      have h4 := congrArg Prod.fst h3
      have h5 := congrArg Prod.snd h3
      dsimp only at h4 h5
      exact Prod.ext (by omega) (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n ≤ P₀.card by exact_mod_cast cardP)
  obtain ⟨P, hPP, gpP, hPn, hPk⟩ := exists_subset d gp hd
  have pt : ∀ x ∈ P, (∃ A ∈ grid (2 * m + 1) (2 * m + 1), hexT (ρ A) = x) ∧
      dist x c < r + 2 * η := fun x hx => by
    have h3 := hPP hx
    rw [hP₀, mem_filter, hQ, mem_image] at h3
    exact ⟨h3.1, Metric.mem_ball.1 h3.2⟩
  refine ⟨P, gpP, hPn, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have dm : diam P ≤ 2 * r + 4 * η := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
      have h3 := (pt x (mem_coe.1 hx)).2
      have h4 := (pt y (mem_coe.1 hy)).2
      have h5 := dist_triangle_right x y c
      linarith
    have md : 1 - 4 * η ≤ minDist P := by
      have nt : (P : Set Plane).Nontrivial := Finset.one_lt_card_iff_nontrivial.1 (by omega)
      refine nt.le_infsep fun x hx y hy hxy => ?_
      obtain ⟨⟨A, hA, rfl⟩, -⟩ := pt x (mem_coe.1 hx)
      obtain ⟨⟨B, hB, rfl⟩, -⟩ := pt y (mem_coe.1 hy)
      have h3 := one_le_dist (A := A) (B := B) fun h => hxy (by rw [h])
      have h4 := near' A hA
      have h5 := near' B hB
      have h6 := dist_triangle4 (hexT (lp A)) (hexT (ρ A)) (hexT (ρ B)) (hexT (lp B))
      rw [dist_comm (hexT (lp A)) (hexT (ρ A))] at h6
      linarith
    exact div_le_div₀ (by positivity) dm (by linarith) md
  · refine le_trans ?_ (hC ρ hp k hk)
    exact_mod_cast (hPk k).trans (ho k)
  · have h3 := (hPk k).trans (ho k)
    rw [no_seven hp hk, card_empty] at h3
    omega

end KHoles

namespace Planar

open KHoles

/-- The upper bounds of Corollary 2 (a) of the companion paper. -/
theorem dense_upper {α : ℝ} (hα : √(2 * √3 / Real.pi) < α) : ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N,
    ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n ∧ spread P ≤ α * √n ∧
      (∀ k, 3 ≤ k → (numHoles k P : ℝ) ≤ C * (n : ℝ) ^ 2) ∧ ∀ k, 7 ≤ k → numHoles k P = 0 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hpi := Real.pi_pos
  obtain ⟨C, hC, H⟩ := crude
  obtain ⟨β, hβ⟩ : ∃ β, β = (√(2 * √3 / Real.pi) + α) / 2 := ⟨_, rfl⟩
  have a0 : 0 < √(2 * √3 / Real.pi) := by positivity
  have b1 : √(2 * √3 / Real.pi) < β := by linarith
  have b2 : β < α := by linarith
  have b0 : 0 < β := by linarith
  -- the density of the lattice
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = Real.pi / (2 * √3) * β ^ 2 - 1 := ⟨_, rfl⟩
  have g0 : 0 < γ := by
    have h4 : 2 * √3 / Real.pi < β ^ 2 := by
      have := pow_lt_pow_left₀ b1 a0.le two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at this
    have h5 : Real.pi / (2 * √3) * (2 * √3 / Real.pi) = 1 := by field_simp
    have h6 := mul_lt_mul_of_pos_left h4 (show 0 < Real.pi / (2 * √3) by positivity)
    linarith
  obtain ⟨η, hη⟩ : ∃ η, η = (α - β) / (4 * (1 + α)) := ⟨_, rfl⟩
  have e0 : 0 < η := by rw [hη]; exact div_pos (by linarith) (by linarith)
  have e1 : 4 * η * (1 + α) = α - β := by
    have : 1 + α ≠ 0 := by linarith
    rw [hη]; field_simp
  have e2 : 4 * η < 1 := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ 1 + α by linarith)
    linarith
  refine ⟨C * (2 * β + 3) ^ 4, max 2 ⌈((3 * β + 3) / γ) ^ 2⌉₊, fun n hn => ?_⟩
  have n2 : 2 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨s, hs⟩ : ∃ s, s = √(n : ℝ) := ⟨_, rfl⟩
  have s2 : s ^ 2 = n := by rw [hs]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  have s1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
  have s3 : (3 * β + 3) / γ ≤ s := by
    rw [hs]
    refine Real.le_sqrt_of_sq_le ?_
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have s4 : 3 * β + 3 ≤ γ * s := by
    rw [div_le_iff₀ g0] at s3; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = β * s / 2 := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈2 * r⌉₊ := ⟨_, rfl⟩
  have m1 : 2 * r ≤ m := hm ▸ Nat.le_ceil _
  have m2 : (m : ℝ) < 2 * r + 1 := hm ▸ Nat.ceil_lt_add_one (by positivity)
  obtain ⟨τ, τ', hτ⟩ := H (2 * m + 1)
  have hn' : (n : ℝ) ≤ 2 * Real.pi / √3 * r ^ 2 - 6 * r - 3 := by
    have h4 : 2 * Real.pi / √3 * r ^ 2 = (γ + 1) * s ^ 2 := by
      rw [hr, hγ]; field_simp; ring
    rw [h4, hr, ← s2]
    have h5 := mul_le_mul_of_nonneg_right s4 (show 0 ≤ s by linarith)
    nlinarith
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := dense_step (τ := τ) (τ' := τ') r0 e0 e2 m1 hn' n2 hτ
  refine ⟨P, p1, p2, p3.trans ?_, fun k hk => (p4 k hk).trans ?_, p5⟩
  · rw [← hs, div_le_iff₀ (by linarith), hr]
    have h4 : 4 * η * (1 + α * s) ≤ 4 * η * ((1 + α) * s) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    have h5 : 4 * η * ((1 + α) * s) = (α - β) * s := by rw [← mul_assoc, e1]
    nlinarith
  · have h4 : ((2 * m + 1 : ℕ) : ℝ) ≤ (2 * β + 3) * s := by
      push_cast; rw [hr] at m2; nlinarith
    have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 4
    rw [← s2, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h5.trans (le_of_eq ?_)) hC
    ring

end Planar
