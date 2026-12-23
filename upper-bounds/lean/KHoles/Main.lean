import KHoles.Total
import KHoles.Cut

/-!
# Theorem 1

For every `n` there is a set of `n` points in general position with few empty triangles,
quadrilaterals, pentagons and hexagons at the same time, and without empty heptagons.
-/

namespace Planar

open Finset KHoles

theorem cst_nonneg (k : ℕ) : 0 ≤ cst k := by
  have h : 0 ≤ ∑' t, lineTerm (k - 2) t := tsum_nonneg fun t => lineTerm_nonneg _ _
  unfold cst kap p
  split_ifs <;> positivity

theorem exists_points {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
    GeneralPosition P ∧ P.card = n ∧ (∀ k, 7 ≤ k → numHoles k P = 0) ∧
      ∀ k, 3 ≤ k → k ≤ 6 → (numHoles k P : ℝ) ≤ (cst k + ε) * (n : ℝ) ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e, e = ε / 4 := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  obtain ⟨K₀, h⟩ := exists_grid e0
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (184 / e)
  obtain ⟨K, hK⟩ : ∃ K, K = K₀ + K₁ + 1 := ⟨_, rfl⟩
  obtain ⟨E, E0, hE⟩ := h K (by omega)
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have K2 : 184 ≤ e * K := by
    rw [div_le_iff₀ e0] at hK₁
    have : (K₁ : ℝ) ≤ K := by exact_mod_cast (by omega : K₁ ≤ K)
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = cst 3 + cst 4 + cst 5 + cst 6 := ⟨_, rfl⟩
  have c3 := cst_nonneg 3
  have c4 := cst_nonneg 4
  have c5 := cst_nonneg 5
  have c6 := cst_nonneg 6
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
  obtain ⟨π, g1, g2, g3, g4⟩ := hE L
  obtain ⟨Q, -, q1, q2, q3⟩ := exists_subset (K * L - n) g1 (n := n) (by rw [g2]; omega)
  refine ⟨Q, q1, q2, fun k hk => ?_, fun k hk3 hk6 => ?_⟩
  · have := q3 k
    rw [g3 k hk] at this
    omega
  · have h1 : (numHoles k Q : ℝ) ≤ numHoles k ((grid K L).image π) := by exact_mod_cast q3 k
    have h2 := g4 k hk3 hk6
    have ck : 0 ≤ cst k ∧ cst k ≤ M := by
      refine ⟨cst_nonneg k, ?_⟩
      have hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk with rfl | rfl | rfl | rfl <;> linarith
    generalize cst k = c at ck h2 ⊢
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
    have h8 : (L : ℝ) * E ≤ e * n ^ 2 := by
      have a1 : (L : ℝ) ≤ 2 * n := by linarith
      have a2 := mul_le_mul_of_nonneg_right a1 E0
      have a3 := mul_le_mul_of_nonneg_right n3 (show (0 : ℝ) ≤ n by positivity)
      linarith
    have e1 : ε = 4 * e := by rw [he]; ring
    rw [e1]
    linarith

/-- **Theorem 1**, with the exact constants. -/
theorem main_theorem {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
    GeneralPosition P ∧ P.card = n ∧
      (numHoles 3 P : ℝ) ≤ (c3 + ε) * (n : ℝ) ^ 2 ∧
      (numHoles 4 P : ℝ) ≤ (c4 + ε) * (n : ℝ) ^ 2 ∧
      (numHoles 5 P : ℝ) ≤ (c5 + ε) * (n : ℝ) ^ 2 ∧
      (numHoles 6 P : ℝ) ≤ (c6 + ε) * (n : ℝ) ^ 2 ∧
      ∀ k, 7 ≤ k → numHoles k P = 0 := by
  obtain ⟨N, hN⟩ := exists_points hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := hN n hn
  obtain ⟨e3, e4, e5, e6⟩ := cst_eq
  refine ⟨P, h1, h2, ?_, ?_, ?_, ?_, h3⟩
  · rw [← e3]; exact h4 3 (by norm_num) (by norm_num)
  · rw [← e4]; exact h4 4 (by norm_num) (by norm_num)
  · rw [← e5]; exact h4 5 (by norm_num) (by norm_num)
  · rw [← e6]; exact h4 6 (by norm_num) (by norm_num)

/-- **Theorem 1**: for all large `n` there is a set of `n` points in general position with at most
`1.6015 n²` empty triangles, `1.8923 n²` empty quadrilaterals, `0.9801 n²` empty pentagons,
`0.1894 n²` empty hexagons and without empty convex polygons with more vertices. -/
theorem theorem_1 : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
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
  obtain ⟨N, hN⟩ := main_theorem e0
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨P, h1, h2, a3, a4, a5, a6, a7⟩ := hN n hn
  have n2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  exact ⟨P, h1, h2, a3.trans (mul_le_mul_of_nonneg_right e3 n2),
    a4.trans (mul_le_mul_of_nonneg_right e4 n2), a5.trans (mul_le_mul_of_nonneg_right e5 n2),
    a6.trans (mul_le_mul_of_nonneg_right e6 n2), a7⟩

/-- The bounds for the Bárány–Valtr functions `h_k(n)`. -/
theorem h_bounds : ∃ N : ℕ, ∀ n ≥ N,
    (h 3 n : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧ (h 4 n : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
      (h 5 n : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧ (h 6 n : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := theorem_1
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨P, h1, h2, a3, a4, a5, a6, -⟩ := hN n hn
  have le : ∀ k, (h k n : ℝ) ≤ numHoles k P := fun k => by
    have : h k n ≤ numHoles k P := Nat.sInf_le ⟨P, h1, h2, rfl⟩
    exact_mod_cast this
  exact ⟨(le 3).trans a3, (le 4).trans a4, (le 5).trans a5, (le 6).trans a6⟩

end Planar
