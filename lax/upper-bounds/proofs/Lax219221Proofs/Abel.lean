import Lax219221Proofs.Period
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Summation with weights

Bounds for sums of periodic functions with decreasing weights. Everything follows from Abel
summation: only the partial sums of the function matter.
-/

namespace Lax219221Proofs

open Finset

theorem abel_aux {d g : ℕ → ℝ} {N : ℕ} (hD : ∀ n ≤ N, 0 ≤ ∑ i ∈ range n, d i)
    (hg : ∀ i, i + 1 < N → g (i + 1) ≤ g i) (n : ℕ) (hn : n < N) :
    (∑ i ∈ range (n + 1), d i) * g n ≤ ∑ i ∈ range (n + 1), d i * g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := hD (n + 1) (by omega)
    have h3 := hg n hn
    rw [sum_range_succ, sum_range_succ (fun i => d i * g i), add_mul]
    linarith [mul_le_mul_of_nonneg_left h3 h2]

/-- Comparison of two sums with decreasing weights. -/
theorem abel {f φ g : ℕ → ℝ} {N : ℕ} (hD : ∀ n ≤ N, ∑ i ∈ range n, f i ≤ ∑ i ∈ range n, φ i)
    (hg : ∀ i, i + 1 < N → g (i + 1) ≤ g i) (h0 : ∀ i < N, 0 ≤ g i) :
    ∑ i ∈ range N, f i * g i ≤ ∑ i ∈ range N, φ i * g i := by
  cases N with
  | zero => simp
  | succ N =>
    have hD' : ∀ n ≤ N + 1, 0 ≤ ∑ i ∈ range n, (φ i - f i) := fun n hn => by
      rw [sum_sub_distrib]; linarith [hD n hn]
    have h1 := abel_aux hD' hg N (by omega)
    have h2 := mul_nonneg (hD' (N + 1) le_rfl) (h0 N (by omega))
    have h3 : ∑ i ∈ range (N + 1), (φ i - f i) * g i =
        ∑ i ∈ range (N + 1), φ i * g i - ∑ i ∈ range (N + 1), f i * g i := by
      simp only [sub_mul, sum_sub_distrib]
    linarith

theorem sum_lin (a b : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (a - b * (i + 1)) = n * a - b * (n * (n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- A periodic function with a decreasing linear weight. -/
theorem lin_sum {W : ℤ → ℝ} {M : ℕ} (hW : Per M W) (hM : 0 < M) (h0 : ∀ x, 0 ≤ W x)
    {c₁ c₂ c₃ s j : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (hs : 0 < s) (hc : c₂ ≤ c₁ * s)
    (hj : 0 ≤ j) {n : ℕ} (hn : n * s ≤ j) :
    ∑ i ∈ range n, W (i + 1) * (c₁ * j - c₂ * (i + 1) + c₃) ≤
      av M W * (c₁ / s - c₂ / (2 * s ^ 2)) * j ^ 2 +
        av M W * (M * (c₁ * j + c₃) + c₃ * (j / s)) := by
  have hm : 0 ≤ av M W := av_nonneg h0
  set m := av M W with hmdef
  have hM' : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have key := abel (f := fun i => W (i + 1)) (φ := fun i => m + if i = 0 then m * M else 0)
    (g := fun i => c₁ * j - c₂ * (i + 1) + c₃) (N := n) ?_ ?_ ?_
  · refine key.trans ?_
    have e1 : ∑ i ∈ range n, (m + if i = 0 then m * M else 0) * (c₁ * j - c₂ * (i + 1) + c₃) =
        m * ∑ i ∈ range n, ((c₁ * j + c₃) - c₂ * (i + 1)) +
          ∑ i ∈ range n, if i = 0 then m * M * (c₁ * j - c₂ * (i + 1) + c₃) else 0 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have e2 : (∑ i ∈ range n, if i = 0 then m * M * (c₁ * j - c₂ * (i + 1) + c₃) else 0) ≤
        m * M * (c₁ * j + c₃) := by
      rw [sum_ite_eq']
      split_ifs
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        push_cast; linarith
      · positivity
    rw [e1, sum_lin]
    -- the main term
    obtain ⟨q, hq⟩ : ∃ q, q = j / s := ⟨_, rfl⟩
    have hjq : j = q * s := by rw [hq]; field_simp
    have hnq : (n : ℝ) ≤ q := by rw [hq, le_div_iff₀ hs]; exact hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have e3 : (c₁ / s - c₂ / (2 * s ^ 2)) * j ^ 2 = c₁ * s * q ^ 2 - c₂ * q ^ 2 / 2 := by
      rw [hjq]; field_simp
    have e4 : n * (c₁ * j + c₃) - c₂ * (n * (n + 1) / 2) ≤
        (c₁ / s - c₂ / (2 * s ^ 2)) * j ^ 2 + c₃ * (j / s) := by
      rw [e3, ← hq, hjq]
      have t1 : (n : ℝ) * c₃ ≤ c₃ * q := by nlinarith
      have t2 : 0 ≤ c₂ * n := by positivity
      have t3 : 0 ≤ (q - n) * (q * (c₁ * s - c₂)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      have t4 : 0 ≤ (q - n) * (c₂ * (q - n)) :=
        mul_nonneg (by linarith) (mul_nonneg h2 (by linarith))
      nlinarith
    have e5 := mul_le_mul_of_nonneg_left e4 hm
    linarith
  · intro k _
    have t1 := hW.sum_le hM h0 1 k
    have t2 : ∀ i : ℕ, W (1 + i) = W (i + 1) := fun i => by rw [add_comm]
    simp only [t2] at t1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · refine t1.trans (le_of_eq ?_)
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 hk)]
      simp; ring
  · intro i _; push_cast; nlinarith
  · intro i hi
    have t1 : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hi
    have t2 : c₂ * ((i : ℝ) + 1) ≤ c₁ * s * n :=
      mul_le_mul hc t1 (by positivity) (by positivity)
    have t3 : c₁ * (n * s) ≤ c₁ * j := mul_le_mul_of_nonneg_left hn h1
    linarith

theorem sum_quad (α β : ℝ) (n : ℕ) :
    ∑ d ∈ range n, (α * (2 * d + 1) + β) = α * (n : ℝ) ^ 2 + β * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- A family with the width `D i`; the number of members with the width `≤ j`, counted with the
weight `F`, is at most `α j² + β j`. -/
theorem pairs {ι : Type*} (I : Finset ι) (D : ι → ℕ) (F : ι → ℝ) {α β : ℝ} {K : ℕ} {g : ℕ → ℝ}
    (hD : ∀ i ∈ I, 1 ≤ D i ∧ D i < K)
    (hS : ∀ j < K, ∑ i ∈ I with D i ≤ j, F i ≤ α * (j : ℝ) ^ 2 + β * j)
    (hg : ∀ d, 1 ≤ d → d + 1 < K → g (d + 1) ≤ g d) (h0 : ∀ d, 1 ≤ d → d < K → 0 ≤ g d) :
    ∑ i ∈ I, F i * g (D i) ≤ ∑ d ∈ range (K - 1), (α * (2 * d + 1) + β) * g (d + 1) := by
  classical
  have maps : ∀ i ∈ I, D i - 1 ∈ range (K - 1) := fun i hi => by
    have := hD i hi; rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to maps]
  have e : ∀ d ∈ range (K - 1), ∑ i ∈ I with D i - 1 = d, F i * g (D i) =
      (∑ i ∈ I with D i - 1 = d, F i) * g (d + 1) := by
    intro d _
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, h⟩ := mem_filter.1 hi
    have := hD i hi
    rw [show D i = d + 1 by omega]
  rw [sum_congr rfl e]
  refine abel (g := fun d => g (d + 1)) ?_ (fun i hi => hg _ (by omega) (by omega))
    fun i hi => h0 _ (by omega) (by omega)
  intro n hn
  rw [sum_quad]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  refine le_trans (le_of_eq ?_) (hS n (by omega))
  have e2 : ∀ d ∈ range n, ∑ i ∈ I with D i - 1 = d, F i =
      ∑ i ∈ (I.filter fun i => D i ≤ n) with D i - 1 = d, F i := by
    intro d hd
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    have hd := mem_range.1 hd
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; have := hD i h1; exact ⟨⟨h1, by omega⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  rw [sum_congr rfl e2]
  refine sum_fiberwise_of_maps_to (fun i hi => ?_) _
  obtain ⟨h1, h2⟩ := mem_filter.1 hi
  have := hD i h1
  rw [mem_range]; omega

theorem harmonic_le (n : ℕ) : ∑ d ∈ range n, 1 / ((d : ℝ) + 1) ≤ 2 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have a := Real.sqrt_nonneg (n : ℝ)
    have b := Real.sqrt_nonneg ((n : ℝ) + 1)
    have a2 := Real.sq_sqrt h0
    have b2 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by linarith)
    have ab : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have b1 : 1 ≤ √((n : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
    push_cast
    have key : 1 / ((n : ℝ) + 1) ≤ 2 * (√((n : ℝ) + 1) - √(n : ℝ)) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (√((n : ℝ) + 1) - √(n : ℝ)) * (√((n : ℝ) + 1) + √(n : ℝ)) = 1 := by nlinarith
      have h2 : √((n : ℝ) + 1) + √(n : ℝ) ≤ 2 * ((n : ℝ) + 1) := by nlinarith
      have h3 : 0 ≤ √((n : ℝ) + 1) - √(n : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    linarith

/-- `pairs` with the number `K - D + c` of positions and the weight `1 / D`. -/
theorem pairs_pos {ι : Type*} (I : Finset ι) (D : ι → ℕ) (F : ι → ℝ) {α β c : ℝ} {K : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hD : ∀ i ∈ I, 1 ≤ D i ∧ D i < K)
    (hS : ∀ j < K, ∑ i ∈ I with D i ≤ j, F i ≤ α * (j : ℝ) ^ 2 + β * j) :
    ∑ i ∈ I, F i * ((K - D i + c) / D i) ≤
      α * (K : ℝ) ^ 2 + 2 * α * c * K + β * (K + c) * (2 * √K) := by
  have key := pairs I D F (g := fun d => ((K : ℝ) - d + c) / d) hD hS ?_ ?_
  · refine key.trans ?_
    have t : ∀ d ∈ range (K - 1), (α * (2 * (d : ℝ) + 1) + β) *
        (((K : ℝ) - ((d + 1 : ℕ) : ℝ) + c) / ((d + 1 : ℕ) : ℝ)) ≤
        2 * α * ((K + c) - 1 * (d + 1)) + β * (K + c) * (1 / ((d : ℝ) + 1)) := by
      intro d hd
      have hd : d + 1 < K := by have := mem_range.1 hd; omega
      have hd' : (d : ℝ) + 1 < K := by exact_mod_cast hd
      have h0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      push_cast
      have e : (2 * α * ((K + c) - 1 * ((d : ℝ) + 1)) + β * (K + c) * (1 / ((d : ℝ) + 1))) *
          ((d : ℝ) + 1) = 2 * α * ((K + c) - ((d : ℝ) + 1)) * ((d : ℝ) + 1) + β * (K + c) := by
        field_simp
      rw [← mul_div_assoc, div_le_iff₀ h0, e]
      have h1 : 0 ≤ (K : ℝ) - (d + 1) + c := by linarith
      nlinarith [mul_nonneg hα h1, mul_nonneg hβ h0.le]
    refine (sum_le_sum t).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_lin]
    have h1 := harmonic_le (K - 1)
    have h2 : √((K - 1 : ℕ) : ℝ) ≤ √(K : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le _ _)
    have h3 : 0 ≤ β * (K + c) := by positivity
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : _ ≤ 2 * √(K : ℝ))) h3
    have h5 : ((K - 1 : ℕ) : ℝ) * (K + c) - 1 * (((K - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) + 1) / 2) ≤
        (K : ℝ) ^ 2 / 2 + c * K := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp
      · have : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hK]; simp
        rw [this]
        have : (1 : ℝ) ≤ K := by exact_mod_cast hK
        nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * α by linarith)
    linarith
  · intro d hd hd'
    have h0 : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : ((d : ℝ) + 1) < K := by exact_mod_cast hd'
    push_cast
    exact div_le_div₀ (by linarith) (by linarith) h0 (by linarith)
  · intro d hd hd'
    have h1 : (d : ℝ) < K := by exact_mod_cast hd'
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- `pairs` with the weight `1 / D`. -/
theorem pairs_inv {ι : Type*} (I : Finset ι) (D : ι → ℕ) {α : ℝ} {K : ℕ} (hα : 0 ≤ α)
    (hD : ∀ i ∈ I, 1 ≤ D i ∧ D i < K)
    (hS : ∀ j < K, (((I.filter fun i => D i ≤ j).card : ℕ) : ℝ) ≤ α * (j : ℝ) ^ 2) :
    ∑ i ∈ I, 1 / (D i : ℝ) ≤ 2 * α * K := by
  have key := pairs I D (fun _ => 1) (β := 0) (α := α) (K := K) (g := fun d => 1 / (d : ℝ)) hD ?_ ?_ ?_
  · simp only [one_mul] at key
    refine key.trans ?_
    have t : ∀ d ∈ range (K - 1), (α * (2 * (d : ℝ) + 1) + 0) * (1 / ((d + 1 : ℕ) : ℝ)) ≤ 2 * α := by
      intro d _
      have h0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      push_cast
      rw [mul_one_div, div_le_iff₀ h0]; nlinarith
    refine (sum_le_sum t).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le _ _
    nlinarith
  · intro j hj
    rw [sum_const, nsmul_eq_mul, mul_one, zero_mul, add_zero]; exact hS j hj
  · intro d hd _
    have h0 : (0 : ℝ) < d := by exact_mod_cast hd
    push_cast
    exact one_div_le_one_div_of_le h0 (by linarith)
  · intro d _ _; positivity

end Lax219221Proofs
