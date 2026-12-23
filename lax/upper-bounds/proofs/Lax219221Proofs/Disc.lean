import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Points of the hexagonal lattice in a disc

The points of the hexagonal lattice with minimum distance `1` have the norms `√(i² + i j + j²)` with
integers `i`, `j`. An open disc of radius `r` with a lattice point as centre contains at least
`2 π r² / √3 - 6 r - 3` lattice points. The points are counted row by row, and the sum over the
rows is compared with an integral.
-/

namespace Lax219221Proofs

open Finset Real MeasureTheory

theorem half_circle : ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = π / 4 := by
  have hc : Continuous fun x : ℝ => √(1 - x ^ 2) := by fun_prop
  have h := integral_sqrt_one_sub_sq
  have h1 : ∫ x in (-1 : ℝ)..0, √(1 - x ^ 2) = ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) fun x : ℝ => √(1 - x ^ 2)
    simp only [neg_sq, neg_zero] at this
    exact this.symm
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1) 0) (hc.intervalIntegrable (μ := volume) 0 1)
  linarith

theorem int_area {r : ℝ} (hr : 0 < r) :
    ∫ y in (0 : ℝ)..(2 * r / √3), √(r ^ 2 - 3 / 4 * y ^ 2) = r ^ 2 * π / (2 * √3) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hc : 2 * r / √3 ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun y : ℝ => √(r ^ 2 - 3 / 4 * y ^ 2)) hc
  have e : ∀ x : ℝ, √(r ^ 2 - 3 / 4 * (2 * r / √3 * x) ^ 2) = r * √(1 - x ^ 2) := fun x => by
    have : r ^ 2 - 3 / 4 * (2 * r / √3 * x) ^ 2 = r ^ 2 * (1 - x ^ 2) := by
      rw [mul_pow, div_pow, h3']; ring
    rw [this, sqrt_mul (by positivity), sqrt_sq hr.le]
  simp only [e, mul_zero, mul_one, smul_eq_mul] at h
  rw [intervalIntegral.integral_const_mul, half_circle] at h
  have h4 : ∫ y in (0 : ℝ)..(2 * r / √3), √(r ^ 2 - 3 / 4 * y ^ 2) =
      2 * r / √3 * (r * (π / 4)) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [h4]; field_simp; ring

theorem int_le_sum {f : ℝ → ℝ} (hf : Continuous f) (ha : AntitoneOn f (Set.Ici 0)) (n : ℕ) :
    ∫ y in (0 : ℝ)..n, f y ≤ ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 n) (hf.intervalIntegrable (μ := volume) n (n + 1 : ℕ))]
    refine add_le_add ih ?_
    have hn : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := intervalIntegral.integral_mono_on hn (hf.intervalIntegrable (μ := volume) _ _)
      (continuous_const.intervalIntegrable (μ := volume) (n : ℝ) (n + 1 : ℕ))
      fun x hx => ha (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans hx.1)) hx.1
    refine this.trans (le_of_eq ?_)
    simp

/-- The integers in an interval. -/
theorem card_row (c : ℝ) {s : ℝ} {I : Finset ℤ} (h : ∀ i : ℤ, ((i : ℝ) + c) ^ 2 < s ^ 2 → i ∈ I)
    (hs : 0 ≤ s) :
    2 * s - 1 ≤ (((I.filter fun i : ℤ => ((i : ℝ) + c) ^ 2 < s ^ 2).card : ℕ) : ℝ) := by
  have sub : Ioo ⌊-c - s⌋ ⌈-c + s⌉ ⊆ I.filter fun i : ℤ => ((i : ℝ) + c) ^ 2 < s ^ 2 := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Ioo.1 hi
    have h3 := Int.floor_lt.1 h1
    have h4 := Int.lt_ceil.1 h2
    have h5 : ((i : ℝ) + c) ^ 2 < s ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    exact mem_filter.2 ⟨h i h5, h5⟩
  have h1 := card_le_card sub
  rw [Int.card_Ioo] at h1
  have h2 : (⌈-c + s⌉ - ⌊-c - s⌋ - 1 : ℤ) ≤
      ((I.filter fun i : ℤ => ((i : ℝ) + c) ^ 2 < s ^ 2).card : ℤ) := by omega
  have h3 : ((⌈-c + s⌉ - ⌊-c - s⌋ - 1 : ℤ) : ℝ) ≤
      (((I.filter fun i : ℤ => ((i : ℝ) + c) ^ 2 < s ^ 2).card : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  have h4 := Int.le_ceil (-c + s)
  have h5 := Int.floor_le (-c - s)
  linarith

/-- The square of the norm of a point of the hexagonal lattice. -/
def hexq (z : ℤ × ℤ) : ℝ := (z.1 : ℝ) ^ 2 + z.1 * z.2 + (z.2 : ℝ) ^ 2

open Classical in
/-- The points of the hexagonal lattice in an open disc of radius `r`. -/
theorem hex_count {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 2 * r ≤ m) :
    2 * π / √3 * r ^ 2 - 6 * r - 3 ≤
      ((((Icc (-(m : ℤ)) m) ×ˢ (Icc (-(m : ℤ)) m)).filter fun z => hexq z < r ^ 2).card : ℝ) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h31 : (1 : ℝ) ≤ √3 := by rw [one_le_sqrt]; norm_num
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈2 * r / √3⌉₊ := ⟨_, rfl⟩
  have J1 : 2 * r / √3 ≤ J := hJ ▸ Nat.le_ceil _
  have J2 : (J : ℝ) < 2 * r / √3 + 1 := hJ ▸ Nat.ceil_lt_add_one (by positivity)
  have J3 : 2 * r / √3 ≤ 2 * r := div_le_self (by positivity) h31
  have J4 : J ≤ m := hJ ▸ Nat.ceil_le.2 (J3.trans hm)
  -- the half length of a row
  let f : ℝ → ℝ := fun y => √(r ^ 2 - 3 / 4 * y ^ 2)
  have fc : Continuous f := by fun_prop
  have f0 : ∀ y, 0 ≤ f y := fun y => sqrt_nonneg _
  have fa : AntitoneOn f (Set.Ici 0) := fun x hx y _ hxy => sqrt_le_sqrt (by
    have := pow_le_pow_left₀ (Set.mem_Ici.1 hx) hxy 2; linarith)
  have cond : ∀ i j : ℤ, hexq (i, j) < r ^ 2 ↔ ((i : ℝ) + j / 2) ^ 2 < f j ^ 2 := by
    intro i j
    have e : hexq (i, j) = ((i : ℝ) + j / 2) ^ 2 + 3 / 4 * (j : ℝ) ^ 2 := by unfold hexq; ring
    rw [e]
    by_cases h : 0 ≤ r ^ 2 - 3 / 4 * (j : ℝ) ^ 2
    · rw [show f j ^ 2 = r ^ 2 - 3 / 4 * (j : ℝ) ^ 2 from sq_sqrt h]
      constructor <;> intro h' <;> linarith
    · have : f j = 0 := sqrt_eq_zero_of_nonpos (by linarith)
      rw [this]
      have := sq_nonneg ((i : ℝ) + j / 2)
      constructor <;> intro h' <;> nlinarith
  -- the rows
  let D := ((Icc (-(m : ℤ)) m) ×ˢ (Icc (-(m : ℤ)) m)).filter fun z => hexq z < r ^ 2
  let Jp := (range (J + 1)).image fun j : ℕ => (j : ℤ)
  let Jn := (range J).image fun j : ℕ => -((j : ℤ) + 1)
  have hd : Disjoint Jp Jn := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    obtain ⟨b, -, h⟩ := mem_image.1 hx'
    omega
  have row : ∀ j ∈ Jp ∪ Jn, 2 * f j - 1 ≤ ((D.filter fun z => z.2 = j).card : ℝ) := by
    intro j hj
    have hj' : |j| ≤ m := by
      rcases mem_union.1 hj with h | h
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 h
        have := mem_range.1 ha; rw [abs_le]; omega
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 h
        have := mem_range.1 ha; rw [abs_le]; omega
    have key := card_row ((j : ℝ) / 2) (s := f j) (I := Icc (-(m : ℤ)) m) (fun i hi => ?_) (f0 j)
    · refine key.trans ?_
      have : ((Icc (-(m : ℤ)) m).filter fun i : ℤ => ((i : ℝ) + j / 2) ^ 2 < f j ^ 2).card ≤
          (D.filter fun z => z.2 = j).card := by
        refine card_le_card_of_injOn (fun i => (i, j)) (fun i hi => ?_) fun a _ b _ h => by
          simpa using h
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hi)
        rw [abs_le] at hj'
        exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨h1, mem_Icc.2 hj'⟩,
          (cond i j).2 h2⟩, rfl⟩)
      exact_mod_cast this
    · have h1 := (cond i j).2 hi
      have h2 : 3 / 4 * (i : ℝ) ^ 2 ≤ hexq (i, j) := by
        unfold hexq; nlinarith [sq_nonneg ((i : ℝ) / 2 + j)]
      have h4 : (i : ℝ) ^ 2 < (m : ℝ) ^ 2 := by
        have : (2 * r) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
        nlinarith
      have h5 := abs_lt_of_sq_lt_sq h4 (Nat.cast_nonneg m)
      have h6 : |i| < m := by exact_mod_cast h5
      rw [abs_lt] at h6
      exact mem_Icc.2 ⟨by omega, by omega⟩
  have total : ∑ j ∈ Jp ∪ Jn, (2 * f j - 1) ≤ (D.card : ℝ) := by
    refine (sum_le_sum row).trans ?_
    have : ∑ j ∈ Jp ∪ Jn, (D.filter fun z => z.2 = j).card ≤ D.card := by
      rw [← card_biUnion]
      · refine card_le_card fun z hz => ?_
        obtain ⟨j, -, h⟩ := mem_biUnion.1 hz
        exact (mem_filter.1 h).1
      · intro a _ b _ hab
        rw [Function.onFun, disjoint_left]
        intro z hz hz'
        exact hab ((mem_filter.1 hz).2.symm.trans (mem_filter.1 hz').2)
    exact_mod_cast this
  rw [sum_union hd, sum_image fun a _ b _ h => by simpa using h,
    sum_image fun a _ b _ h => by simpa using h] at total
  have neg : ∀ j : ℕ, f ((-((j : ℤ) + 1) : ℤ) : ℝ) = f ((j + 1 : ℕ) : ℝ) := fun j => by
    simp only [f]; push_cast; congr 2; ring
  simp only [neg, Int.cast_natCast] at total
  have s1 := sum_range_succ' (fun j : ℕ => 2 * f j - 1) J
  have s2 : ∑ j ∈ range (J + 1), (2 * f j - 1) = 2 * ∑ j ∈ range (J + 1), f j - (J + 1) := by
    rw [sum_sub_distrib, ← mul_sum]; simp
  have s3 : f ((0 : ℕ) : ℝ) = r := by simp only [f]; norm_num; exact sqrt_sq hr.le
  rw [s3] at s1
  -- the integral
  have i1 := int_le_sum fc fa (J + 1)
  have i2 : ∫ y in (0 : ℝ)..(2 * r / √3), f y ≤ ∫ y in (0 : ℝ)..((J + 1 : ℕ) : ℝ), f y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (fc.intervalIntegrable (μ := volume) 0 (2 * r / √3))
      (fc.intervalIntegrable (μ := volume) (2 * r / √3) ((J + 1 : ℕ) : ℝ))]
    have : 0 ≤ ∫ y in (2 * r / √3)..((J + 1 : ℕ) : ℝ), f y :=
      intervalIntegral.integral_nonneg (by push_cast; linarith) fun y _ => f0 y
    linarith
  rw [int_area hr] at i2
  have e : 4 * (r ^ 2 * π / (2 * √3)) = 2 * π / √3 * r ^ 2 := by field_simp; ring
  linarith

end Lax219221Proofs
