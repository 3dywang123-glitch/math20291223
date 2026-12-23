import Lax219221.Constants
import Lax219221.HoleNumbers
import Lax219221.PerturbedGrid
import Lax219221.Position
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.Total

/-!
# Square grids

For suitable signatures the perturbed `M × M` grid has only `O(M⁴)` holes with `k` vertices, for
every `k`, and no holes with more than six vertices. This is used for the companion paper on point
sets of small spread; the constant is not important there.
-/

namespace Lax219221Proofs

open Lax219221.Position Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (c3 c4 c)
open Lax219221.HoleNumbers (h)
open Lax219221.PerturbedGrid (grid)
open Finset

theorem quad_le {M D x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (hD : 0 < D) (h : D ≤ M ∨ x = 0) :
    x * (M * (M / D + 1)) ≤ 2 * M ^ 2 * (x / D) := by
  rcases h with h | h
  · have h1 : 1 ≤ M / D := (one_le_div hD).2 h
    have h2 : x * (M * (M / D + 1)) ≤ x * (M * (M / D + M / D)) := by gcongr
    refine h2.trans (le_of_eq ?_)
    ring
  · rw [h]; simp

theorem PHI_le (K : ℕ) : PHI K ≤ (K : ℝ) ^ 2 := by
  unfold PHI
  have h : ∀ i ∈ range K, ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) * ((K : ℝ) - ((i + 1 : ℕ) : ℝ)) ≤
      K := fun i hi => by
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast mem_range.1 hi
    have h2 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    refine (mul_le_of_le_one_left (by linarith) (tot_div_le i)).trans (by linarith)
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, sq]

theorem N3_le (s s' : ℤ) (K : ℕ) (τ : Signature) (e : ℕ) : N3 s s' K τ e ≤ K := by
  unfold N3
  split_ifs
  · have := card_filter_le (range (K - 2 * e)) fun x : ℕ => τ.s 0 x = s ∧ τ.s (vr e) x = s'
    rw [card_range] at this
    exact_mod_cast this.trans (Nat.sub_le _ _)
  · positivity

theorem THR_le (s s' : ℤ) (K : ℕ) (τ : Signature) : THR s s' K τ ≤ (K : ℝ) ^ 2 := by
  rw [← THR_eq]
  have h : ∀ i ∈ range K, ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) * N3 s s' K τ (i + 1) ≤ K :=
    fun i _ => (mul_le_of_le_one_left (N3_nonneg _ _ _ _ _) (tot_div_le i)).trans (N3_le _ _ _ _ _)
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, sq]

theorem mu_g2_le (k K : ℕ) (τ : Signature) {q : ℕ × ℕ} (h : ¬(q.1 ≤ 1 ∧ q.2 ≤ 1)) :
    (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2 ≤
      16 * (K : ℝ) ^ 2 * ((1 / 2) ^ (q.1 - 1) * (1 / 2) ^ (q.2 - 1)) := by
  have h1 := g2_le h K τ
  have h2 : (mu k q.1 q.2 : ℝ) ≤ 4 := by exact_mod_cast mu_le k q.1 q.2
  exact (mul_le_mul h2 h1 (g2_nonneg _ _ _ _) (by norm_num)).trans (le_of_eq (by ring))

theorem codes_le (k K : ℕ) (τ : Signature) :
    ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2 ≤ 144 * (K : ℝ) ^ 2 := by
  have h1 : ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2 ≤
      ∑ q ∈ cds K, 16 * (K : ℝ) ^ 2 * ((1 / 2) ^ (q.1 - 1) * (1 / 2) ^ (q.2 - 1)) :=
    sum_le_sum fun q hq => mu_g2_le k K τ (mem_filter.1 hq).2
  have h2 : ∑ q ∈ cds K, ((1 / 2 : ℝ) ^ (q.1 - 1) * (1 / 2) ^ (q.2 - 1)) ≤ 9 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
    have e : ∑ q ∈ range (K + 1) ×ˢ range (K + 1), ((1 / 2 : ℝ) ^ (q.1 - 1) * (1 / 2) ^ (q.2 - 1)) =
        (∑ c ∈ range (K + 1), (1 / 2 : ℝ) ^ (c - 1)) * ∑ c ∈ range (K + 1), (1 / 2 : ℝ) ^ (c - 1) := by
      rw [sum_mul_sum, sum_product]
    rw [e]
    have h3 := sum_half_le (K + 1)
    have h4 : 0 ≤ ∑ c ∈ range (K + 1), (1 / 2 : ℝ) ^ (c - 1) := sum_nonneg fun _ _ => by positivity
    nlinarith
  rw [← mul_sum] at h1
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 16 * (K : ℝ) ^ 2 by positivity)
  linarith

theorem crude : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, ∃ τ τ' : Signature, ∀ π, Pert M M τ τ' π → ∀ k, 3 ≤ k →
    ((hls M M π k).card : ℝ) ≤ C * (M : ℝ) ^ 4 := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑' t, tE t := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ tsum_nonneg tE_nonneg
  refine ⟨3 * T + 500, by positivity, fun M => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_tail (Ico 2 M) (fun t ht => (mem_Ico.1 ht).1) M
  obtain ⟨τ', hτ'⟩ := exists_col M
  refine ⟨τ, τ', fun π hp k hk => ?_⟩
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  rcases le_or_gt 7 k with h7 | h7
  · rw [no_seven hp h7, card_empty, Nat.cast_zero]; positivity
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have : hls 0 0 π k = ∅ := by
      refine eq_empty_of_forall_notMem fun S hS => ?_
      obtain ⟨h1, h2, -⟩ := mem_hls.1 hS
      have : S = ∅ := by simpa [grid] using h2
      rw [this, card_empty] at h1; omega
    rw [this, card_empty, Nat.cast_zero]; positivity
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have M2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have M4 : (M : ℝ) ^ 4 = (M : ℝ) ^ 2 * (M : ℝ) ^ 2 := by ring
  have M22 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
  have key := classes_bound (k := k) hp hk
  -- one line
  have b1 : ∑ t ∈ Ico 2 M, ∑ i ∈ range (M / t), ∑ x ∈ range (M - t * (i + 1)),
      pr τ t (k - 2) (vr (i + 1)) (vn (i + 1)) x *
        (M * ((M / t + 1 + ((i + 1 : ℕ) : ℝ)) * (((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ)))) ≤
      3 * (M : ℝ) ^ 2 * gS (Ico 2 M) M τ (k - 2) := by
    unfold gS N1
    simp only [mul_sum]
    refine sum_le_sum fun t ht => sum_le_sum fun i hi => sum_le_sum fun x _ => ?_
    obtain ⟨t2, tM⟩ := mem_Ico.1 ht
    have t0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have h1 : (1 : ℝ) ≤ M / t := (one_le_div t0).2 (by exact_mod_cast tM.le)
    have h2 : ((i + 1 : ℕ) : ℝ) ≤ M / t :=
      le_trans (by exact_mod_cast mem_range.1 hi) (Nat.cast_div_le (α := ℝ))
    have h3 := pr_nonneg τ t (k - 2) (vr (i + 1)) (vn (i + 1)) x
    have h4 : (0 : ℝ) ≤ ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) := by positivity
    have h5 : (M : ℝ) * ((M / t + 1 + ((i + 1 : ℕ) : ℝ)) * (((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ))) ≤
        M * ((3 * (M / t)) * (((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ))) := by
      gcongr; linarith
    refine (mul_le_mul_of_nonneg_left h5 h3).trans (le_of_eq ?_)
    ring
  have b1' : gS (Ico 2 M) M τ (k - 2) ≤ T * (M : ℝ) ^ 2 := by
    refine le_trans ?_ (hτ.trans (mul_le_mul_of_nonneg_right ?_ M22))
    · exact single_le_sum (f := fun j => gS (Ico 2 M) M τ j) (fun j _ => gS_nonneg _ _ _ _)
        (mem_range.2 (by omega))
    · exact hT ▸ summable_tE.sum_le_tsum _ fun t _ => tE_nonneg t
  have b2 : ∑ y ∈ range M, ∑ t ∈ Ico 2 M, pr τ' t (k - 2) 0 0 y ≤ 40 * (M : ℝ) ^ 2 :=
    le_trans (single_le_sum (f := fun j => ∑ y ∈ range M, ∑ t ∈ Ico 2 M, pr τ' t j 0 0 y)
      (fun j _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nonneg _ _ _ _ _ _)
      (mem_range.2 (by omega))) hτ'
  -- two lines
  have b3 : ∑ q ∈ cds M, (mu k q.1 q.2 : ℝ) * ∑ e ∈ I2 M q.1 q.2,
      (xc M τ q.1 q.2 e.1 e.2 : ℝ) * (M * (M / (wd q.1 q.2 e.1 e.2).toNat + 1)) ≤
      2 * (M : ℝ) ^ 2 * ∑ q ∈ cds M, (mu k q.1 q.2 : ℝ) * g2 M τ q.1 q.2 := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    have h1 : ∑ e ∈ I2 M q.1 q.2, (xc M τ q.1 q.2 e.1 e.2 : ℝ) *
        (M * (M / (wd q.1 q.2 e.1 e.2).toNat + 1)) ≤ 2 * (M : ℝ) ^ 2 * g2 M τ q.1 q.2 := by
      unfold g2
      rw [mul_sum]
      refine sum_le_sum fun e he => ?_
      obtain ⟨-, -, -, h2, h3, -⟩ := I2_width (mem_filter.1 hq).2 he
      exact quad_le M0 (Nat.cast_nonneg _) (by exact_mod_cast h2) (Or.inl (by exact_mod_cast h3.le))
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (mu k q.1 q.2))
    linarith
  have b3' := codes_le k M τ
  have cop : ∀ q ∈ Cop M, ((max q.1 q.2 : ℕ) : ℝ) ≤ M := fun q hq => by
    have := mem_product.1 (mem_filter.1 hq).1
    have h1 := mem_range.1 this.1
    have h2 := mem_range.1 this.2
    exact_mod_cast (max_lt h1 h2).le
  -- triangles
  have b5 : (if k = 3 then ∑ q ∈ Cop M, ((M - max q.1 q.2 : ℕ) : ℝ) *
      (M * (M / (max q.1 q.2 : ℕ) + 1)) else 0) ≤ 6 * ((M : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
    split_ifs with h
    · have h1 : ∑ q ∈ Cop M, ((M - max q.1 q.2 : ℕ) : ℝ) * (M * (M / (max q.1 q.2 : ℕ) + 1)) ≤
          2 * (M : ℝ) ^ 2 * ∑ q ∈ Cop M, ((M - max q.1 q.2 : ℕ) : ℝ) / (max q.1 q.2 : ℕ) := by
        rw [mul_sum]
        exact sum_le_sum fun q hq => quad_le M0 (Nat.cast_nonneg _)
          (by exact_mod_cast max_pos hq) (Or.inl (cop q hq))
      have h2 := tri_sum M
      have h3 := PHI_le M
      have h4 := mul_le_mul_of_nonneg_left (show ∑ q ∈ Cop M, ((M - max q.1 q.2 : ℕ) : ℝ) /
        (max q.1 q.2 : ℕ) ≤ 3 * (M : ℝ) ^ 2 by linarith) (show 0 ≤ 2 * (M : ℝ) ^ 2 by positivity)
      linarith
    · positivity
  -- parallelograms
  have b6 : (if k = 4 then ∑ q ∈ Cop M, ((M - (q.1 + q.2) : ℕ) : ℝ) *
      (M * (M / (q.1 + q.2 : ℕ) + 1)) else 0) ≤ 4 * ((M : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
    split_ifs with h
    · have h1 : ∑ q ∈ Cop M, ((M - (q.1 + q.2) : ℕ) : ℝ) * (M * (M / (q.1 + q.2 : ℕ) + 1)) ≤
          2 * (M : ℝ) ^ 2 * ∑ q ∈ Cop M, ((M - (q.1 + q.2) : ℕ) : ℝ) / (q.1 + q.2 : ℕ) := by
        rw [mul_sum]
        refine sum_le_sum fun q hq => quad_le M0 (Nat.cast_nonneg _) ?_ ?_
        · have := max_pos hq
          exact_mod_cast (by omega : 0 < q.1 + q.2)
        · rcases le_total (q.1 + q.2) M with h5 | h5
          · exact Or.inl (by exact_mod_cast h5)
          · exact Or.inr (by rw [Nat.sub_eq_zero_of_le h5, Nat.cast_zero])
      have h2 := par_sum M
      have h3 := PHI_le M
      have h4 := mul_le_mul_of_nonneg_left (show ∑ q ∈ Cop M, ((M - (q.1 + q.2) : ℕ) : ℝ) /
        (q.1 + q.2 : ℕ) ≤ 2 * (M : ℝ) ^ 2 by linarith) (show 0 ≤ 2 * (M : ℝ) ^ 2 by positivity)
      linarith
    · positivity
  -- three lines
  have b7 : (Nat.choose 3 (k - 3) : ℝ) * ∑ q ∈ Cop M, ((X3 M τ q).card : ℝ) *
      (M * (M / (2 * max q.1 q.2 : ℕ) + 1)) ≤ 18 * ((M : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
    have h1 : ∑ q ∈ Cop M, ((X3 M τ q).card : ℝ) * (M * (M / (2 * max q.1 q.2 : ℕ) + 1)) ≤
        2 * (M : ℝ) ^ 2 * ∑ q ∈ Cop M, ((X3 M τ q).card : ℝ) / (2 * max q.1 q.2 : ℕ) := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => quad_le M0 (Nat.cast_nonneg _) ?_ ?_
      · have := max_pos hq
        exact_mod_cast (by omega : 0 < 2 * max q.1 q.2)
      · rcases le_total (2 * max q.1 q.2) M with h5 | h5
        · exact Or.inl (by exact_mod_cast h5)
        · refine Or.inr ?_
          unfold X3
          rw [Nat.sub_eq_zero_of_le h5]; simp
    have h2 := three_sum M τ
    have h3 := THR_le 1 (-1) M τ
    have h3' := THR_le (-1) 1 M τ
    have h4 := mul_le_mul_of_nonneg_left (show ∑ q ∈ Cop M, ((X3 M τ q).card : ℝ) /
      (2 * max q.1 q.2 : ℕ) ≤ 3 * (M : ℝ) ^ 2 by linarith) (show 0 ≤ 2 * (M : ℝ) ^ 2 by positivity)
    have h5 : (Nat.choose 3 (k - 3) : ℝ) ≤ 3 := by
      have : Nat.choose 3 (k - 3) ≤ 3 := by
        obtain h | h | h | h : k - 3 = 0 ∨ k - 3 = 1 ∨ k - 3 = 2 ∨ k - 3 = 3 := by omega
        all_goals rw [h]; decide
      exact_mod_cast this
    have h6 : 0 ≤ ∑ q ∈ Cop M, ((X3 M τ q).card : ℝ) * (M * (M / (2 * max q.1 q.2 : ℕ) + 1)) :=
      sum_nonneg fun _ _ => by positivity
    have h7 := mul_le_mul h5 (h1.trans h4) h6 (by norm_num)
    linarith
  have c1 := mul_le_mul_of_nonneg_left b1' (show 0 ≤ 3 * (M : ℝ) ^ 2 by positivity)
  have c2 : (M : ℝ) * ∑ y ∈ range M, ∑ t ∈ Ico 2 M, pr τ' t (k - 2) 0 0 y ≤
      40 * ((M : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left b2 M0
    have h2 := mul_le_mul_of_nonneg_right M2 (show 0 ≤ 40 * (M : ℝ) ^ 2 by positivity)
    linarith
  have c3 := mul_le_mul_of_nonneg_left b3' (show 0 ≤ 2 * (M : ℝ) ^ 2 by positivity)
  have c4 : (M : ℝ) * (12 * (M : ℝ)) ^ 2 ≤ 144 * ((M : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_right M2 (show 0 ≤ 144 * (M : ℝ) ^ 2 by positivity)
    linarith
  rw [M4]
  linarith

end Lax219221Proofs
