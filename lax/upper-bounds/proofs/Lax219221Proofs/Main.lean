import Lax219221.Constants
import Lax219221.FewHoles
import Lax219221.GridCount
import Lax219221.HoleNumberBounds
import Lax219221.HoleNumbers
import Lax219221.PerturbedGrid
import Lax219221.PointSets
import Lax219221.RemovingPoints
import Lax219221Proofs.Pert
import Lax219221Proofs.Cut

/-!
# Point sets with few holes

For every `n` there is a set of `n` points in general position with few empty triangles, quadrilaterals,
pentagons and hexagons at the same time, and without empty heptagons.
-/

namespace Lax219221Proofs

open Lax219221.Constants (c3 c4 c5 c6 c constants_lt)
open Lax219221.HoleNumbers (h)
open Lax219221.PerturbedGrid (points)
open Lax219221.PointSets (Plane GeneralPosition numHoles)
open Lax219221.RemovingPoints (exists_subset)
open Finset

/-- The constants are not negative, because the numbers of holes are not negative. -/
theorem c_nonneg {k : ℕ} (h3 : 3 ≤ k) (h6 : k ≤ 6) : 0 ≤ c k := by
  by_contra! hc
  obtain ⟨K₀, h⟩ := Lax219221.GridCount.numHoles_le (η := -c k / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (185 / (-c k / 2))
  have hd : 0 < -c k / 2 := by linarith
  obtain ⟨K, hK, hKM⟩ : ∃ K, K₀ ≤ K ∧ M + 1 ≤ K := ⟨max K₀ (M + 1), le_max_left _ _, le_max_right _ _⟩
  have hK1 : (M : ℝ) + 1 ≤ K := by exact_mod_cast hKM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hKd : 185 ≤ K * (-c k / 2) := by
    rw [div_lt_iff₀ hd] at hM
    nlinarith
  obtain ⟨τ, E, hE, h⟩ := h K hK
  obtain ⟨L, hL⟩ := exists_nat_gt E
  obtain ⟨τ', h⟩ := h L
  obtain ⟨δ, ε, ε', h⟩ := forSmall_exists h
  have h1 := (Nat.cast_nonneg _).trans (h k h3 h6)
  have h2 : 185 * (K * (L : ℝ) ^ 2) ≤ K * (-c k / 2) * (K * (L : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hKd (by positivity)
  have h4 : 1 * (L : ℝ) ^ 2 ≤ K * (L : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : 0 < (L : ℝ) * (L - E) := mul_pos (by linarith) (by linarith)
  have e1 : (c k + -c k / 2) * ((K : ℝ) * L) ^ 2 = -(K * (-c k / 2) * (K * (L : ℝ) ^ 2)) := by ring
  rw [e1] at h1
  linarith

/--
---
conclusion: Lax219221.FewHoles.exists_points
---
First $K$ is chosen so large that the estimate for the perturbed grids holds and $184K\,L^2$ is small in comparison with $(KL)^2$. For large $n$
let $L$ be the smallest number with $KL\ge n$. The perturbed grid with $K$ columns and $L$ rows has at least $n$ and at most $n+K$ points, and we remove points
until $n$ points are left. This creates no new holes.
-/
theorem exists_points_proof {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
    GeneralPosition P ∧ P.card = n ∧
      (∀ k, 3 ≤ k → k ≤ 6 → (numHoles k P : ℝ) ≤ (c k + ε) * (n : ℝ) ^ 2) ∧
      ∀ k, 7 ≤ k → numHoles k P = 0 := by
  obtain ⟨e, he⟩ : ∃ e, e = ε / 4 := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  obtain ⟨K₀, h⟩ := Lax219221.GridCount.numHoles_le e0
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (184 / e)
  obtain ⟨K, hK⟩ : ∃ K, K = K₀ + K₁ + 1 := ⟨_, rfl⟩
  obtain ⟨τ, E, E0, hE⟩ := h K (by omega)
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have K2 : 184 ≤ e * K := by
    rw [div_le_iff₀ e0] at hK₁
    have : (K₁ : ℝ) ≤ K := by exact_mod_cast (by omega : K₁ ≤ K)
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = c 3 + c 4 + c 5 + c 6 := ⟨_, rfl⟩
  have m3 := c_nonneg (k := 3) (by norm_num) (by norm_num)
  have m4 := c_nonneg (k := 4) (by norm_num) (by norm_num)
  have m5 := c_nonneg (k := 5) (by norm_num) (by norm_num)
  have m6 := c_nonneg (k := 6) (by norm_num) (by norm_num)
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (K + 3 * K * (M + 2 * e) / e + 2 * E / e)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : K + 3 * K * (M + 2 * e) / e + 2 * E / e ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have p1 : 0 ≤ 3 * K * (M + 2 * e) / e := by positivity
  have p2 : 0 ≤ 2 * E / e := by positivity
  have n1 : (K : ℝ) ≤ n := by linarith
  have n2 : 3 * K * (M + 2 * e) ≤ e * n := by
    have : 3 * K * (M + 2 * e) / e ≤ n := by linarith
    rwa [div_le_iff₀ e0, mul_comm (n : ℝ)] at this
  have n3 : 2 * E ≤ e * n := by
    have : 2 * E / e ≤ n := by linarith
    rwa [div_le_iff₀ e0, mul_comm (n : ℝ)] at this
  obtain ⟨L, hL⟩ : ∃ L, L = n / K + 1 := ⟨_, rfl⟩
  have K0 : 0 < K := by omega
  have L1 : n < K * L := by rw [hL]; exact Nat.lt_mul_div_succ n K0
  have L2 : K * L ≤ n + K := by
    rw [hL, mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n K) K
  have L3 : L ≤ n + 1 := by rw [hL]; exact Nat.add_le_add_right (Nat.div_le_self n K) 1
  have L2' : (K : ℝ) * L ≤ n + K := by exact_mod_cast L2
  have L3' : (L : ℝ) ≤ n + 1 := by exact_mod_cast L3
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  obtain ⟨τ', hτ'⟩ := hE L
  obtain ⟨δ, ε₁, ε₂, ⟨g1, g2⟩, g3, g4⟩ := forSmall_exists
    (forSmall_and (Lax219221.PerturbedGrid.generalPosition K L τ τ')
      (forSmall_and (Lax219221.PerturbedGrid.no_large_holes K L τ τ') hτ'))
  generalize points K L τ τ' δ ε₁ ε₂ = P₀ at g1 g2 g3 g4
  obtain ⟨Q, -, q1, q2, q3⟩ := exists_subset (K * L - n) g1 (n := n) (by rw [g2]; omega)
  refine ⟨Q, q1, q2, fun k hk3 hk6 => ?_, fun k hk => ?_⟩
  · have h1 : (numHoles k Q : ℝ) ≤ numHoles k P₀ := by exact_mod_cast q3 k
    have h2 := g4 k hk3 hk6
    have ck : 0 ≤ c k ∧ c k ≤ M := by
      refine ⟨c_nonneg hk3 hk6, ?_⟩
      have hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk with rfl | rfl | rfl | rfl <;> linarith
    generalize c k = c at ck h2 ⊢
    have h3 : 184 * K * (L : ℝ) ^ 2 ≤ e * ((K : ℝ) * L) ^ 2 := by
      have := mul_le_mul_of_nonneg_right K2 (show 0 ≤ (K : ℝ) * (L : ℝ) ^ 2 by positivity)
      nlinarith
    have h4 : ((K : ℝ) * L) ^ 2 ≤ (n + K) ^ 2 := pow_le_pow_left₀ (by positivity) L2' 2
    have h5 : ((n : ℝ) + K) ^ 2 ≤ n ^ 2 + 3 * K * n := by nlinarith
    have h6 : (c + 2 * e) * ((K : ℝ) * L) ^ 2 ≤ (c + 2 * e) * (n ^ 2 + 3 * K * n) :=
      mul_le_mul_of_nonneg_left (h4.trans h5) (by linarith)
    have h7 : (c + 2 * e) * (3 * K * n) ≤ e * n ^ 2 := by
      have a1 : 3 * K * (c + 2 * e) ≤ 3 * K * (M + 2 * e) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a2 := mul_le_mul_of_nonneg_right (a1.trans n2) (show (0 : ℝ) ≤ n by positivity)
      linarith
    have h8 : E * (L : ℝ) ≤ e * n ^ 2 := by
      have a1 : (L : ℝ) ≤ 2 * n := by linarith
      have a2 := mul_le_mul_of_nonneg_right a1 E0
      have a3 := mul_le_mul_of_nonneg_right n3 (show (0 : ℝ) ≤ n by positivity)
      linarith
    have e1 : ε = 4 * e := by rw [he]; ring
    rw [e1]
    linarith
  · have := q3 k
    rw [g3 k hk] at this
    exact Nat.le_zero.1 this

/--
---
conclusion: Lax219221.FewHoles.exists_points_decimal
---
The constants $c_k$ are smaller than the rounded values, so $\varepsilon$ can be chosen as the smallest of the four differences.
-/
theorem exists_points_decimal_proof : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
    GeneralPosition P ∧ P.card = n ∧
      (numHoles 3 P : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧
      (numHoles 4 P : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
      (numHoles 5 P : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧
      (numHoles 6 P : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2 ∧
      ∀ k, 7 ≤ k → numHoles k P = 0 := by
  obtain ⟨h3, h4, h5, h6⟩ := constants_lt
  obtain ⟨ε, e0, e3, e4, e5, e6⟩ : ∃ ε : ℝ, 0 < ε ∧ c3 + ε ≤ 1.6015 ∧ c4 + ε ≤ 1.8923 ∧
      c5 + ε ≤ 0.9801 ∧ c6 + ε ≤ 0.1894 := by
    refine ⟨min (min (1.6015 - c3) (1.8923 - c4)) (min (0.9801 - c5) (0.1894 - c6)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    · have := (min_le_left (min (1.6015 - c3) (1.8923 - c4)) (min (0.9801 - c5) (0.1894 - c6))).trans
        (min_le_left _ _)
      linarith
    · have := (min_le_left (min (1.6015 - c3) (1.8923 - c4)) (min (0.9801 - c5) (0.1894 - c6))).trans
        (min_le_right _ _)
      linarith
    · have := (min_le_right (min (1.6015 - c3) (1.8923 - c4)) (min (0.9801 - c5) (0.1894 - c6))).trans
        (min_le_left _ _)
      linarith
    · have := (min_le_right (min (1.6015 - c3) (1.8923 - c4)) (min (0.9801 - c5) (0.1894 - c6))).trans
        (min_le_right _ _)
      linarith
  obtain ⟨N, hN⟩ := Lax219221.FewHoles.exists_points e0
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨P, h1, h2, a, a7⟩ := hN n hn
  have a3 := a 3 (by norm_num) (by norm_num)
  have a4 := a 4 (by norm_num) (by norm_num)
  have a5 := a 5 (by norm_num) (by norm_num)
  have a6 := a 6 (by norm_num) (by norm_num)
  have n2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  exact ⟨P, h1, h2, a3.trans (mul_le_mul_of_nonneg_right e3 n2),
    a4.trans (mul_le_mul_of_nonneg_right e4 n2), a5.trans (mul_le_mul_of_nonneg_right e5 n2),
    a6.trans (mul_le_mul_of_nonneg_right e6 n2), a7⟩

/--
---
conclusion: Lax219221.HoleNumberBounds.h_le
---
The number $h_k(n)$ is at most the number of $k$-holes of the set in the theorem on point sets with few holes.
-/
theorem h_le_proof : ∃ N : ℕ, ∀ n ≥ N,
    (h 3 n : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧ (h 4 n : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
      (h 5 n : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧ (h 6 n : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := Lax219221.FewHoles.exists_points_decimal
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨P, h1, h2, a3, a4, a5, a6, -⟩ := hN n hn
  have le : ∀ k, (h k n : ℝ) ≤ numHoles k P := fun k => by
    have : h k n ≤ numHoles k P := Nat.sInf_le ⟨P, h1, h2, rfl⟩
    exact_mod_cast this
  exact ⟨(le 3).trans a3, (le 4).trans a4, (le 5).trans a5, (le 6).trans a6⟩

end Lax219221Proofs
