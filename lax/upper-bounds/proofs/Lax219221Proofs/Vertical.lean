import Lax219221.HoleNumbers
import Lax219221.LatticePolygons
import Lax219221.OneLineHoles
import Lax219221.PointSets
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.Classes

/-!
# Holes on vertical lines

There are at most `O(K L²)` holes on one or two neighbouring vertical lines.
-/

namespace Lax219221Proofs

open Lax219221.LatticePolygons Lax219221.OneLineHoles Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.HoleNumbers (h)
open Lax219221.PointSets (Plane)
open Finset

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane} {k : ℕ} {F : Finset (Finset (ℤ × ℤ))}

theorem card_unit_le (T : Finset Unit) : (T.card : ℝ) ≤ 1 := by
  exact_mod_cast (card_le_univ T).trans (by simp)

theorem col_bound (hp : Pert K L τ τ' π) (hk3 : 3 ≤ k)
    (h : ∀ S ∈ F, S.card = k ∧ Hl K L π S ∧ ∃ A t H, OnLine S A (0, 1) t H) :
    (F.card : ℝ) ≤ K * ∑ y ∈ range L, ∑ t ∈ Ico 2 L, pr τ' t (k - 2) 0 0 y := by
  classical
  have key := card_param F
    ((range K).sigma fun _ => (range L).sigma fun y => (Ico 2 L).sigma fun t =>
      hk (Kind.next^[0] .F) (τ'.restrict y 0 0) t k)
    (fun i (_ : Unit) S => S = i.2.2.2.image (ln (i.1, i.2.1) (0, 1))) (fun _ => 1) ?_ ?_ ?_
  · refine key.trans (le_of_eq ?_)
    have e : ∀ x ∈ range K, ∑ y ∈ range L, ∑ t ∈ Ico 2 L,
        ∑ _H ∈ hk (Kind.next^[0] .F) (τ'.restrict y 0 0) t k, (1 : ℝ) =
        ∑ y ∈ range L, ∑ t ∈ Ico 2 L, pr τ' t (k - 2) 0 0 y := by
      intro x _
      refine sum_congr rfl fun y _ => sum_congr rfl fun t ht => ?_
      have := (mem_Ico.1 ht).1
      rw [sum_const, nsmul_eq_mul, mul_one, card_hk 0 0 y t (by omega) (by omega)]
    rw [sum_sigma]
    simp only [sum_sigma]
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]
  · intro S hS
    obtain ⟨hc, hl, ⟨x, y⟩, t, H, h3, h4, h5, h6, h7, h8⟩ := h S hS
    have m : ∀ i ∈ H, ln (x, y) (0, 1) i ∈ S := fun i hi => h7 ▸ mem_image_of_mem _ hi
    have g0 := mem_grid.1 (hl.1 (m 0 h4))
    have g1 := mem_grid.1 (hl.1 (m t h5))
    simp only [ln, zero_mul, mul_zero, mul_one, add_zero] at g0 g1
    have hrow := (hp.col (x, y)).line hl (t := t) (by exact_mod_cast (by omega : 0 < t)) h6 h4 h5 m
    lift x to ℕ using g0.1.1
    lift y to ℕ using g0.2.1
    have e1 : x < K := by exact_mod_cast g0.1.2
    have e2 : y < L := by exact_mod_cast g0.2.2
    have e3 : t < L := by omega
    exact ⟨⟨x, y, t, H⟩, mem_sigma.2 ⟨mem_range.2 e1, mem_sigma.2 ⟨mem_range.2 e2, mem_sigma.2
      ⟨mem_Ico.2 ⟨h3, e3⟩, mem_filter.2 ⟨hrow, by rw [h8, hc]⟩⟩⟩⟩, (), h7⟩
  · rintro i t S S' h1 h2
    rw [h1, h2]
  · exact fun _ _ T _ => card_unit_le T

/-! ### Two vertical lines -/

/-- The condition for the first point of a chain with the code `c` on a vertical line. -/
def AllS (τ : Signature) (s : ℤ) (c y : ℕ) : Prop := ∀ l ∈ range (c - 1), τ.s l (0 + (y : ℤ)) = s

open Classical in
/-- The first points of the chains with the code `c` on a vertical line. -/
noncomputable def ysL (τ : Signature) (s : ℤ) (L c : ℕ) : Finset ℕ :=
  (range L).filter fun y : ℕ => AllS τ s c y

theorem mem_ysL {s : ℤ} {c y : ℕ} :
    y ∈ ysL τ s L c ↔ y < L ∧ AllS τ s c y := by
  classical unfold ysL; rw [mem_filter, mem_range]

/-- The chains of one kind on a vertical line. -/
noncomputable def Vs (τ : Signature) (s : ℤ) (L : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, Finset ℤ) :=
  ((range (L + 1)).filter fun c => sn c < L).sigma fun c => (ysL τ s L c).sigma fun _ => chs c

theorem card_chs (c : ℕ) : (chs c).card ≤ 2 := by
  match c with
  | 0 => simp [chs]
  | 1 => simp [chs]
  | c + 2 => exact card_le_two

theorem sum_half_le (n : ℕ) : ∑ c ∈ range n, (1 / 2 : ℝ) ^ (c - 1) ≤ 3 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    have h := sum_le_hasSum (range n) (fun i _ => by positivity) hasSum_geometric_two
    simp only [Nat.add_sub_cancel]
    norm_num at h ⊢
    linarith

theorem card_Vs (τ : Signature) {s : ℤ} (hs : s = 1 ∨ s = -1) (L : ℕ) :
    ((Vs τ s L).card : ℝ) ≤ 12 * L := by
  classical
  unfold Vs
  rw [card_sigma]
  push_cast
  have key : ∀ c ∈ (range (L + 1)).filter fun c => sn c < L,
      (((ysL τ s L c).sigma fun _ => chs c).card : ℝ) ≤ 4 * L * (1 / 2) ^ (c - 1) := by
    intro c hc
    have h1 := (mem_filter.1 hc).2
    have h2 : 2 ^ (c - 1) ≤ L := by
      cases c with
      | zero => simp only [sn] at h1; norm_num; omega
      | succ c => simp only [sn] at h1; exact h1.le
    have h2' : (2 : ℝ) ^ (c - 1) ≤ L := by exact_mod_cast h2
    have h3 := count_signs τ (fun _ => s) (fun _ => hs) (Finset.Subset.refl (range (c - 1))) 0 L
    rw [card_range] at h3
    have h3 : ((ysL τ s L c).card : ℝ) ≤ (L + 2 ^ (c - 1)) * (1 / 2) ^ (c - 1) := by
      unfold ysL AllS; convert h3
    rw [card_sigma, sum_const, smul_eq_mul]
    push_cast
    have h4 : ((chs c).card : ℝ) ≤ 2 := by exact_mod_cast card_chs c
    have h5 : (0 : ℝ) < (1 / 2) ^ (c - 1) := by positivity
    have h6 : ((L : ℝ) + 2 ^ (c - 1)) * (1 / 2) ^ (c - 1) ≤ (2 * L) * (1 / 2) ^ (c - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) h5.le
    refine (mul_le_mul (h3.trans h6) h4 (by positivity) (by positivity)).trans (le_of_eq (by ring))
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum]
  have h1 : ∑ c ∈ (range (L + 1)).filter (fun c => sn c < L), (1 / 2 : ℝ) ^ (c - 1) ≤ 3 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
      (sum_half_le (L + 1))
  have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * L by positivity)
  linarith

theorem mem_Vs {s : ℤ} {c y : ℕ} {I : Finset ℤ} (hI : I ∈ chs c) (h1 : y < L)
    (h2 : y + sn c < L) (h3 : ∀ l < c - 1, τ.s (0 + l) y = s) :
    (⟨c, y, I⟩ : Σ _ : ℕ, Σ _ : ℕ, Finset ℤ) ∈ Vs τ s L := by
  have h4 := code_le (K := L) (c := c) (a := 1) le_rfl (by omega)
  refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_range.2 h4, by simp only; omega⟩, mem_sigma.2
    ⟨mem_ysL.2 ⟨h1, fun l hl => ?_⟩, hI⟩⟩
  have := h3 l (mem_range.1 hl)
  rwa [zero_add] at this ⊢

theorem col_two_bound
    (h : ∀ S ∈ F, S.card = k ∧ Hl K L π S ∧ ∃ A w c c' I J, OnLines S A (0, 1) w I J ∧
      I ∈ chs c ∧ J ∈ chs c' ∧ Q2 τ' c c' 0 A.2 (A.2 + w.2)) :
    (F.card : ℝ) ≤ K * (12 * L) ^ 2 := by
  classical
  have key := card_param F (range K ×ˢ (Vs τ' 1 L ×ˢ Vs τ' (-1) L))
    (fun i (_ : Unit) S => S = i.2.1.2.2.image (ln (i.1, i.2.1.2.1) (0, 1)) ∪
      i.2.2.2.2.image (ln ((i.1 : ℤ) - 1, i.2.2.2.1) (0, 1))) (fun _ => 1) ?_ ?_ ?_
  · refine key.trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one, card_product, card_product, card_range]
    push_cast
    have a := card_Vs τ' (Or.inl rfl) L
    have b := card_Vs τ' (Or.inr rfl) L
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul a b (by positivity) (by positivity)) (by positivity)
  · intro S hS
    obtain ⟨hc, hl, ⟨x, y⟩, ⟨a', b'⟩, c, c', I, J, ⟨h2, h3, h4⟩, h5, h6, h7⟩ := h S hS
    simp only [det, zero_mul, one_mul, zero_sub] at h2
    obtain rfl : a' = -1 := by omega
    simp only [Q2] at h7
    obtain ⟨i0, i1, -, -⟩ := chs_mem h5
    obtain ⟨j0, j1, -, -⟩ := chs_mem h6
    rw [sp_eq] at i1 j1
    have mI : ∀ i ∈ I, ln (x, y) (0, 1) i ∈ S := fun i hi =>
      h3 ▸ mem_union_left _ (mem_image_of_mem _ hi)
    have mJ : ∀ i ∈ J, ln ((x, y) + (-1, b')) (0, 1) i ∈ S := fun i hi =>
      h3 ▸ mem_union_right _ (mem_image_of_mem _ hi)
    have g0 := mem_grid.1 (hl.1 (mI _ i0))
    have g1 := mem_grid.1 (hl.1 (mI _ i1))
    have g2 := mem_grid.1 (hl.1 (mJ _ j0))
    have g3 := mem_grid.1 (hl.1 (mJ _ j1))
    simp only [ln, Prod.mk_add_mk, zero_mul, mul_zero, mul_one, add_zero] at g0 g1 g2 g3
    lift x to ℕ using g0.1.1
    lift y to ℕ using g0.2.1
    obtain ⟨y', hy'⟩ : ∃ y' : ℕ, (y : ℤ) + b' = y' := ⟨((y : ℤ) + b').toNat, by omega⟩
    rw [hy'] at g2 g3 h7
    refine ⟨(x, ⟨c, y, I⟩, ⟨c', y', J⟩), mem_product.2 ⟨mem_range.2 (by simp only; omega), mem_product.2
      ⟨mem_Vs h5 (by omega) (by omega) h7.1, mem_Vs h6 (by omega) (by omega) h7.2⟩⟩, (), ?_⟩
    rw [h3, Prod.mk_add_mk, hy', ← sub_eq_add_neg]
  · rintro i t S S' h1 h2
    rw [h1, h2]
  · exact fun _ _ T _ => card_unit_le T

end Lax219221Proofs
