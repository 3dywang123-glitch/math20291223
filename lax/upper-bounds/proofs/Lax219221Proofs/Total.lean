import Lax219221.ConstantSums
import Lax219221.Constants
import Lax219221.GridCount
import Lax219221.HoleNumbers
import Lax219221.LatticePolygons
import Lax219221.OneLineHoles
import Lax219221.PerturbedGrid
import Lax219221.PointSets
import Lax219221.Position
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.ConstantSums
import Lax219221Proofs.XSum
import Lax219221Proofs.Codes

/-!
# The number of holes of the perturbed grid

`grid_bound` puts the seven classes together, `exists_sig` chooses the signature, and
`exists_grid` is the result for a grid with `K` columns and `L` rows, for fixed `K`.
-/

namespace Lax219221Proofs

open Lax219221.LatticePolygons Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
  Lax219221.TwoLineSums
open Lax219221.ConstantSums (lam)
open Lax219221.Constants (p c)
open Lax219221.HoleNumbers (h)
open Lax219221.PerturbedGrid (pert points ForSmall)
open Lax219221.PointSets (Plane numHoles)
open Finset

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane} {k : ℕ}

theorem quad_lin {α : Type*} (I : Finset α) (w D : α → ℝ) (L : ℝ) :
    ∑ q ∈ I, w q * (L * (L / D q + 1)) = L ^ 2 * ∑ q ∈ I, w q / D q + L * ∑ q ∈ I, w q := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun q _ => by ring

/-- The coefficient of `L²` in the bound for the number of holes with `k` vertices. -/
noncomputable def Gk (k K : ℕ) (τ : Signature) : ℝ :=
  gS (Ico 2 K) K τ (k - 2) + ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2 +
    (if k = 3 then 2 * PHI K + K else 0) + (if k = 4 then PHI K + K else 0) +
    (Nat.choose 3 (k - 3) : ℝ) * (1 / 2 * THR 1 (-1) K τ + 1 / 2 * THR (-1) 1 K τ + 2 * K)

theorem card_triP : triP.card = 3 := by decide

theorem card_parP : parP.card = 4 := by decide

theorem card_verP_union {T : Finset (ℤ × ℤ)} (hT : T ⊆ midP) : (verP ∪ T).card ≤ 6 := by
  have h1 := card_le_card hT
  have h2 : midP.card = 3 := by decide
  have h3 : verP.card = 3 := by decide
  have := card_union_le verP T
  omega

/-- The seven classes of holes. -/
theorem classes_bound (hp : Pert K L τ τ' π) (h3 : 3 ≤ k) : ((hls K L π k).card : ℝ) ≤
    ∑ t ∈ Ico 2 K, ∑ i ∈ range (K / t), ∑ x ∈ range (K - t * (i + 1)),
      pr τ t (k - 2) (vr (i + 1)) (vn (i + 1)) x *
        (L * ((L / t + 1 + ((i + 1 : ℕ) : ℝ)) * (((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ)))) +
    K * ∑ y ∈ range L, ∑ t ∈ Ico 2 L, pr τ' t (k - 2) 0 0 y +
    ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * ∑ e ∈ I2 K q.1 q.2,
      (xc K τ q.1 q.2 e.1 e.2 : ℝ) * (L * (L / (wd q.1 q.2 e.1 e.2).toNat + 1)) +
    K * (12 * (L : ℝ)) ^ 2 +
    (if k = 3 then ∑ q ∈ Cop K, ((K - max q.1 q.2 : ℕ) : ℝ) *
      (L * (L / (max q.1 q.2 : ℕ) + 1)) else 0) +
    (if k = 4 then ∑ q ∈ Cop K, ((K - (q.1 + q.2) : ℕ) : ℝ) *
      (L * (L / (q.1 + q.2 : ℕ) + 1)) else 0) +
    (Nat.choose 3 (k - 3) : ℝ) * ∑ q ∈ Cop K, ((X3 K τ q).card : ℝ) *
      (L * (L / (2 * max q.1 q.2 : ℕ) + 1)) := by
  classical
  -- the classes
  let F1 := (hls K L π k).filter fun S =>
    ∃ A v t H, 0 < v.1 ∧ Int.gcd v.1 v.2 = 1 ∧ OnLine S A v t H
  let F2 := (hls K L π k).filter fun S => ∃ A t H, OnLine S A (0, 1) t H
  let F3 := (hls K L π k).filter fun S => ∃ A v w c c' I J, 0 < v.1 ∧ OnLines S A v w I J ∧
    I ∈ chs c ∧ J ∈ chs c' ∧ Q2 τ c c' (vr v.1.toNat) A.1 (A.1 + w.1) ∧ ¬(c ≤ 1 ∧ c' ≤ 1)
  let F4 := (hls K L π k).filter fun S => ∃ A w c c' I J, OnLines S A (0, 1) w I J ∧
    I ∈ chs c ∧ J ∈ chs c' ∧ Q2 τ' c c' 0 A.2 (A.2 + w.2)
  let F5 := (hls K L π k).filter fun S =>
    ∃ A v w, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp triP A v w
  let F6 := (hls K L π k).filter fun S =>
    ∃ A v w, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp parP A v w
  let F7 := (hls K L π k).filter fun S => ∃ A v w, ∃ T ⊆ midP, det v w = 1 ∧ 0 ≤ v.1 ∧
    0 ≤ w.1 ∧ S = tp (verP ∪ T) A v w ∧ (0 < v.1 → 0 < w.1 → Q3 τ A.1 v.1 w.1)
  have m : ∀ {q : Finset (ℤ × ℤ) → Prop} [DecidablePred q] {S},
      S ∈ (hls K L π k).filter q → S.card = k ∧ Hl K L π S ∧ q S := fun h =>
    ⟨(mem_hls.1 (mem_filter.1 h).1).1, (mem_hls.1 (mem_filter.1 h).1).2, (mem_filter.1 h).2⟩
  have sub : hls K L π k ⊆ F1 ∪ (F2 ∪ (F3 ∪ (F4 ∪ (F5 ∪ (F6 ∪ F7))))) := by
    intro S hS
    obtain ⟨h1, h2⟩ := mem_hls.1 hS
    simp only [mem_union]
    rcases cover hp h2 (by omega) with h | h | h | h | h | h | h
    · exact Or.inl (mem_filter.2 ⟨hS, h⟩)
    · exact Or.inr (Or.inl (mem_filter.2 ⟨hS, h⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨hS, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨hS, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨hS, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨hS, h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.2 ⟨hS, h⟩))))))
  have total : ((hls K L π k).card : ℝ) ≤ F1.card + F2.card + F3.card + F4.card + F5.card +
      F6.card + F7.card := by
    have h1 := card_le_card sub
    have a1 := card_union_le F1 (F2 ∪ (F3 ∪ (F4 ∪ (F5 ∪ (F6 ∪ F7)))))
    have a2 := card_union_le F2 (F3 ∪ (F4 ∪ (F5 ∪ (F6 ∪ F7))))
    have a3 := card_union_le F3 (F4 ∪ (F5 ∪ (F6 ∪ F7)))
    have a4 := card_union_le F4 (F5 ∪ (F6 ∪ F7))
    have a5 := card_union_le F5 (F6 ∪ F7)
    have a6 := card_union_le F6 F7
    have : (hls K L π k).card ≤ F1.card + F2.card + F3.card + F4.card + F5.card +
      F6.card + F7.card := by omega
    exact_mod_cast this
  have b1 := line_bound (F := F1) hp h3 fun S hS => m hS
  have b2 := col_bound (F := F2) hp h3 fun S hS => m hS
  have b3 := two_bound (F := F3) hp fun S hS => m hS
  have b4 := col_two_bound (F := F4) (K := K) (L := L) (τ' := τ') (π := π) (k := k) fun S hS => m hS
  have b5 : (F5.card : ℝ) ≤ (if k = 3 then ∑ q ∈ Cop K, ((K - max q.1 q.2 : ℕ) : ℝ) *
      (L * (L / (max q.1 q.2 : ℕ) + 1)) else 0) := by
    split_ifs with h
    · exact tri_bound (K := K) (L := L) (π := π) (F := F5) fun S hS => (m hS).2
    · have : F5 = ∅ := by
        refine eq_empty_of_forall_notMem fun S hS => h ?_
        obtain ⟨h1, -, A, v, w, h2, -, -, h4⟩ := m hS
        rw [← h1, h4, card_tp h2, card_triP]
      rw [this, card_empty, Nat.cast_zero]
  have b6 : (F6.card : ℝ) ≤ (if k = 4 then ∑ q ∈ Cop K, ((K - (q.1 + q.2) : ℕ) : ℝ) *
      (L * (L / (q.1 + q.2 : ℕ) + 1)) else 0) := by
    split_ifs with h
    · exact par_bound (K := K) (L := L) (π := π) (F := F6) fun S hS => (m hS).2
    · have : F6 = ∅ := by
        refine eq_empty_of_forall_notMem fun S hS => h ?_
        obtain ⟨h1, -, A, v, w, h2, -, -, h4⟩ := m hS
        rw [← h1, h4, card_tp h2, card_parP]
      rw [this, card_empty, Nat.cast_zero]
  have b7 := three_bound (K := K) (L := L) (π := π) (τ := τ) (F := F7) h3 fun S hS => m hS
  linarith

theorem grid_bound (h3 : 3 ≤ k) (K : ℕ) (τ : Signature) : ∃ E : ℝ, 0 ≤ E ∧
    ∀ (L : ℕ) (τ' : Signature) (π : ℤ × ℤ → Plane), Pert K L τ τ' π →
      ((hls K L π k).card : ℝ) ≤ (L : ℝ) ^ 2 * Gk k K τ + L * E +
        K * ∑ y ∈ range L, ∑ t ∈ Ico 2 L, pr τ' t (k - 2) 0 0 y + K * (12 * (L : ℝ)) ^ 2 := by
  classical
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = ∑ t ∈ Ico 2 K, ∑ i ∈ range (K / t),
      ∑ x ∈ range (K - t * (i + 1)), pr τ t (k - 2) (vr (i + 1)) (vn (i + 1)) x *
        ((1 + ((i + 1 : ℕ) : ℝ)) * (((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ))) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : ℝ, E2 = ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) *
      ∑ e ∈ I2 K q.1 q.2, (xc K τ q.1 q.2 e.1 e.2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ E3 : ℝ, E3 = ∑ q ∈ Cop K, ((K - max q.1 q.2 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨E4, hE4⟩ : ∃ E4 : ℝ, E4 = ∑ q ∈ Cop K, ((K - (q.1 + q.2) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨E5, hE5⟩ : ∃ E5 : ℝ, E5 = (Nat.choose 3 (k - 3) : ℝ) *
      ∑ q ∈ Cop K, ((X3 K τ q).card : ℝ) := ⟨_, rfl⟩
  have p1 : 0 ≤ E1 := by
    rw [hE1]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (pr_nonneg _ _ _ _ _ _) (by positivity)
  have p2 : 0 ≤ E2 := by rw [hE2]; positivity
  have p3 : 0 ≤ E3 := by rw [hE3]; positivity
  have p4 : 0 ≤ E4 := by rw [hE4]; positivity
  have p5 : 0 ≤ E5 := by rw [hE5]; positivity
  refine ⟨E1 + E2 + E3 + E4 + E5, by positivity, fun L τ' π hp => ?_⟩
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have key := classes_bound (k := k) hp h3
  have b1 : ∑ t ∈ Ico 2 K, ∑ i ∈ range (K / t), ∑ x ∈ range (K - t * (i + 1)),
      pr τ t (k - 2) (vr (i + 1)) (vn (i + 1)) x *
        (L * ((L / t + 1 + ((i + 1 : ℕ) : ℝ)) * (((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ)))) =
      (L : ℝ) ^ 2 * gS (Ico 2 K) K τ (k - 2) + L * E1 := by
    rw [hE1, gS]
    simp only [N1, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    ring
  have b3 : ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * ∑ e ∈ I2 K q.1 q.2,
      (xc K τ q.1 q.2 e.1 e.2 : ℝ) * (L * (L / (wd q.1 q.2 e.1 e.2).toNat + 1)) =
      (L : ℝ) ^ 2 * ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2 + L * E2 := by
    rw [hE2, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [quad_lin, g2]; ring
  have b5 : (if k = 3 then ∑ q ∈ Cop K, ((K - max q.1 q.2 : ℕ) : ℝ) *
      (L * (L / (max q.1 q.2 : ℕ) + 1)) else 0) ≤
      (L : ℝ) ^ 2 * (if k = 3 then 2 * PHI K + K else 0) + L * E3 := by
    split_ifs with h
    · rw [quad_lin, hE3]
      have := mul_le_mul_of_nonneg_left (tri_sum K) (sq_nonneg (L : ℝ))
      linarith
    · positivity
  have b6 : (if k = 4 then ∑ q ∈ Cop K, ((K - (q.1 + q.2) : ℕ) : ℝ) *
      (L * (L / (q.1 + q.2 : ℕ) + 1)) else 0) ≤
      (L : ℝ) ^ 2 * (if k = 4 then PHI K + K else 0) + L * E4 := by
    split_ifs with h
    · rw [quad_lin, hE4]
      have := mul_le_mul_of_nonneg_left (par_sum K) (sq_nonneg (L : ℝ))
      linarith
    · positivity
  have b7 : (Nat.choose 3 (k - 3) : ℝ) * ∑ q ∈ Cop K, ((X3 K τ q).card : ℝ) *
      (L * (L / (2 * max q.1 q.2 : ℕ) + 1)) ≤ (L : ℝ) ^ 2 * ((Nat.choose 3 (k - 3) : ℝ) *
      (1 / 2 * THR 1 (-1) K τ + 1 / 2 * THR (-1) 1 K τ + 2 * K)) + L * E5 := by
    rw [quad_lin, hE5]
    have h4 := mul_le_mul_of_nonneg_left (three_sum K τ)
      (show 0 ≤ (L : ℝ) ^ 2 * (Nat.choose 3 (k - 3) : ℝ) by positivity)
    linarith
  rw [b1, b3] at key
  unfold Gk
  linarith

/-- There are no holes with more than six vertices. -/
theorem no_seven (hp : Pert K L τ τ' π) (h7 : 7 ≤ k) : hls K L π k = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun S hS => ?_
  obtain ⟨h1, h2⟩ := mem_hls.1 hS
  have zero : ∀ {x : ℝ}, (({S} : Finset (Finset (ℤ × ℤ))).card : ℝ) ≤ x → x = 0 → False :=
    fun h h' => by rw [card_singleton, h'] at h; norm_num at h
  have pz : ∀ (τ : Signature) (t : ℕ), 2 ≤ t → ∀ r n x, pr τ t (k - 2) r n x = 0 :=
    fun τ t ht r n x => pr_zero τ ht (by omega) r n x
  rcases cover hp h2 (by omega) with h | h | h | h | h | h | h
  · refine zero (line_bound (k := k) (F := {S}) hp (by omega) fun S' hS' => ?_) ?_
    · rw [mem_singleton.1 hS']; exact ⟨h1, h2, h⟩
    · refine sum_eq_zero fun t ht => sum_eq_zero fun i _ => sum_eq_zero fun x _ => ?_
      rw [pz τ t (mem_Ico.1 ht).1, zero_mul]
  · refine zero (col_bound (k := k) (F := {S}) hp (by omega) fun S' hS' => ?_) ?_
    · rw [mem_singleton.1 hS']; exact ⟨h1, h2, h⟩
    · rw [sum_eq_zero, mul_zero]
      exact fun y _ => sum_eq_zero fun t ht => pz τ' t (mem_Ico.1 ht).1 _ _ _
  · obtain ⟨A, v, w, c, c', I, J, -, ⟨-, -, h3⟩, h4, h5, -⟩ := h
    have := (chs_mem h4).2.2.2
    have := (chs_mem h5).2.2.2
    omega
  · obtain ⟨A, w, c, c', I, J, ⟨-, -, h3⟩, h4, h5, -⟩ := h
    have := (chs_mem h4).2.2.2
    have := (chs_mem h5).2.2.2
    omega
  · obtain ⟨A, v, w, h3, -, -, h4⟩ := h
    have : S.card = 3 := by rw [h4, card_tp h3, card_triP]
    omega
  · obtain ⟨A, v, w, h3, -, -, h4⟩ := h
    have : S.card = 4 := by rw [h4, card_tp h3, card_parP]
    omega
  · obtain ⟨A, v, w, T, hT, h3, -, -, h4, -⟩ := h
    have : S.card = (verP ∪ T).card := by rw [h4, card_tp h3]
    have := card_verP_union hT
    omega

/-! ### The choice of the signature -/

/-- The constant `c_k`. -/
noncomputable def cst (k : ℕ) : ℝ :=
  p * (kap k + (if k = 3 then 2 else 0) + (if k = 4 then 1 else 0) +
    (Nat.choose 3 (k - 3) : ℝ) / 24 + ∑' t, lineTerm (k - 2) t)

/-- The constant is that of the concept `Constants`. -/
theorem cst_eq (h3 : 3 ≤ k) (h6 : k ≤ 6) : cst k = c k := by
  obtain ⟨k3, k4, k5, k6⟩ := kappa_eq
  rw [c_eq_line h3 h6]
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  · rw [k3]; simp only [cst, lam, kap, m1, m2, m3]; norm_num
  · rw [k4]; simp only [cst, lam, kap, m1, m2, m3]; norm_num [Nat.choose]
  · rw [k5]; simp only [cst, lam, kap, m1, m2, m3]; norm_num [Nat.choose]
  · rw [k6]; simp only [cst, lam, kap, m1, m2, m3]; norm_num

theorem lim_lin (c : ℝ) : Lim (fun K _ => c * (K : ℝ)) 0 := by
  refine Lim.mk' fun ε hε => ⟨0, |c|, by linarith, fun K _ => ?_⟩
  have h0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have s1 : (1 : ℝ) ≤ √((K : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
  have h1 : c * K ≤ |c| * K := mul_le_mul_of_nonneg_right (le_abs_self c) h0
  have h2 : (K : ℝ) ≤ (K + 1) * √((K : ℝ) + 1) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  linarith

/-- The part of the coefficient with short lines. -/
theorem lim_main (h3 : 3 ≤ k) (h6 : k ≤ 6) (T : ℕ) : Lim (fun K τ => gS (Ico 2 T) K τ (k - 2) +
    ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2 +
    (if k = 3 then 2 * PHI K + K else 0) + (if k = 4 then PHI K + K else 0) +
    (Nat.choose 3 (k - 3) : ℝ) * (1 / 2 * THR 1 (-1) K τ + 1 / 2 * THR (-1) 1 K τ + 2 * K))
    (cst k) := by
  have hp0 : 0 ≤ p := by unfold p; positivity
  have a1 : Lim (fun K τ => gS (Ico 2 T) K τ (k - 2)) (∑ t ∈ Ico 2 T, p * lineTerm (k - 2) t) := by
    unfold gS
    refine Lim.sum _ fun t ht => ?_
    have h2 := (mem_Ico.1 ht).1
    have t0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    refine ((lim_line h2 (k - 2) Signature.std).const_mul (a := 1 / (t : ℝ)) (by positivity)).mono
      (fun _ _ => le_rfl) (le_of_eq ?_)
    field_simp
  have a2 := lim_codes k
  have a3 : Lim (fun K _ => if k = 3 then 2 * PHI K + K else 0) (if k = 3 then 2 * p else 0) := by
    split_ifs
    · refine ((lim_phi.const_mul (a := 2) (by norm_num)).add (lim_lin 1)).mono (fun K _ => ?_) (by linarith)
      rw [one_mul]; exact le_rfl
    · exact Lim.zero
  have a4 : Lim (fun K _ => if k = 4 then PHI K + K else 0) (if k = 4 then p else 0) := by
    split_ifs
    · refine (lim_phi.add (lim_lin 1)).mono (fun K _ => ?_) (by linarith)
      rw [one_mul]; exact le_rfl
    · exact Lim.zero
  have a5 : Lim (fun K τ => (Nat.choose 3 (k - 3) : ℝ) *
      (1 / 2 * THR 1 (-1) K τ + 1 / 2 * THR (-1) 1 K τ + 2 * K))
      ((Nat.choose 3 (k - 3) : ℝ) * (1 / 2 * (p / 24) + 1 / 2 * (p / 24) + 0)) :=
    ((((lim_three (Or.inl rfl) (Or.inr rfl)).const_mul (by norm_num)).add
      ((lim_three (Or.inr rfl) (Or.inl rfl)).const_mul (by norm_num))).add (lim_lin 2)).const_mul
        (by positivity)
  refine ((((a1.add a2).add a3).add a4).add a5).mono (fun _ _ => le_rfl) ?_
  rw [← mul_sum]
  have h7 : ∑ t ∈ Ico 2 T, lineTerm (k - 2) t ≤ ∑' t, lineTerm (k - 2) t :=
    (summable_line (by omega)).sum_le_tsum _ fun t _ => lineTerm_nonneg _ _
  have h8 := mul_le_mul_of_nonneg_left h7 hp0
  unfold cst
  have e3 : (if k = 3 then 2 * p else 0) = p * (if k = 3 then 2 else 0) := by split_ifs <;> ring
  have e4 : (if k = 4 then p else 0) = p * (if k = 4 then 1 else 0) := by split_ifs <;> ring
  rw [e3, e4]
  linarith

/-- For all large `K` there is a signature which is good for `k = 3, 4, 5, 6`. -/
theorem exists_sig {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ τ, ∀ k, 3 ≤ k → k ≤ 6 →
    Gk k K τ ≤ (cst k + ε) * (K : ℝ) ^ 2 := by
  -- the tail of the series
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, ∑' t, tE t - ε / 2 < ∑ t ∈ range T₀, tE t :=
    ((summable_tE.hasSum.tendsto_sum_nat).eventually (lt_mem_nhds (by linarith))).exists
  obtain ⟨T, hT⟩ : ∃ T, T = T₀ + 2 := ⟨_, rfl⟩
  have hTt : ∑' t, tE t - ε / 2 < ∑ t ∈ range T, tE t :=
    hT₀.trans_le (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun t _ _ => tE_nonneg t)
  have hl : ∀ k, 3 ≤ k → k ≤ 6 → ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ τ, gS (Ico 2 T) K τ (k - 2) +
      ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2 +
      (if k = 3 then 2 * PHI K + K else 0) + (if k = 4 then PHI K + K else 0) +
      (Nat.choose 3 (k - 3) : ℝ) * (1 / 2 * THR 1 (-1) K τ + 1 / 2 * THR (-1) 1 K τ + 2 * K) ≤
      (cst k + ε / 2) * (K : ℝ) ^ 2 := fun k h3 h6 => lim_main h3 h6 T (ε / 2) (by linarith)
  obtain ⟨k3, h3⟩ := hl 3 (by norm_num) (by norm_num)
  obtain ⟨k4, h4⟩ := hl 4 (by norm_num) (by norm_num)
  obtain ⟨k5, h5⟩ := hl 5 (by norm_num) (by norm_num)
  obtain ⟨k6, h6⟩ := hl 6 (by norm_num) (by norm_num)
  refine ⟨T + k3 + k4 + k5 + k6, fun K hK => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_tail (Ico T K) (fun t ht => by have := (mem_Ico.1 ht).1; omega) K
  refine ⟨τ, fun k hk3 hk6 => ?_⟩
  have tail : ∑ t ∈ Ico T K, tE t ≤ ε / 2 := by
    rw [sum_Ico_eq_sub _ (by omega : T ≤ K)]
    have := summable_tE.sum_le_tsum (range K) fun t _ => tE_nonneg t
    linarith
  have h7 : gS (Ico T K) K τ (k - 2) ≤ ε / 2 * (K : ℝ) ^ 2 := by
    refine le_trans ?_ (hτ.trans (mul_le_mul_of_nonneg_right tail (by positivity)))
    exact single_le_sum (f := fun j => gS (Ico T K) K τ j) (fun j _ => gS_nonneg _ _ _ _)
      (mem_range.2 (by omega))
  have h8 : gS (Ico 2 K) K τ (k - 2) = gS (Ico 2 T) K τ (k - 2) + gS (Ico T K) K τ (k - 2) := by
    unfold gS
    rw [sum_Ico_consecutive _ (by omega) (by omega)]
  have h9 : gS (Ico 2 T) K τ (k - 2) + ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2 +
      (if k = 3 then 2 * PHI K + K else 0) + (if k = 4 then PHI K + K else 0) +
      (Nat.choose 3 (k - 3) : ℝ) * (1 / 2 * THR 1 (-1) K τ + 1 / 2 * THR (-1) 1 K τ + 2 * K) ≤
      (cst k + ε / 2) * (K : ℝ) ^ 2 := by
    obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    · exact h3 K (by omega) τ
    · exact h4 K (by omega) τ
    · exact h5 K (by omega) τ
    · exact h6 K (by omega) τ
  unfold Gk
  rw [h8]
  linarith

/--
---
conclusion: Lax219221.PerturbedGrid.no_large_holes
---
The set of lattice points which belongs to a hole lies on one line, on two consecutive parallel lines, or in a triangle with at most six
points. On two lines there are at most three points on each line, because there are no caps with four elements. On one line the average number of holes with
more than six vertices is $0$, because the polynomials $E_t$ have degree at most $4$.
-/
theorem no_large_holes_proof (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
    ∀ k, 7 ≤ k → numHoles k (points K L τ τ' δ ε ε') = 0 := by
  refine forSmall_mono (forSmall_pert K L τ τ') fun δ ε ε' h k hk => ?_
  have := numHoles_le h k
  rw [no_seven h hk, card_empty] at this
  exact Nat.le_zero.1 this

/--
---
conclusion: Lax219221.GridCount.numHoles_le
---
The holes are divided into seven classes: holes on one line, on two lines and on three lines, and the lines can be vertical or not. For
fixed $K$ the numbers of these holes are estimated by sums over residue classes. The averages over all signatures of the sums which belong to
the one-line holes with long spans are small, hence there is a signature $\tau$ for which they are small. For the other sums the limits
are determined for every signature. The holes on vertical lines contribute only $O(KL^2)$.
-/
theorem numHoles_le_proof {η : ℝ} (hη : 0 < η) : ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ (τ : Signature) (E : ℝ), 0 ≤ E ∧
    ∀ L : ℕ, ∃ τ' : Signature, ForSmall fun δ ε ε' => ∀ k, 3 ≤ k → k ≤ 6 →
      (numHoles k (points K L τ τ' δ ε ε') : ℝ) ≤
        (c k + η) * ((K : ℝ) * L) ^ 2 + E * L + 184 * K * (L : ℝ) ^ 2 := by
  obtain ⟨K₀, h⟩ := exists_sig hη
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨τ, hτ⟩ := h K hK
  obtain ⟨E3, p3, h3⟩ := grid_bound (k := 3) (by norm_num) K τ
  obtain ⟨E4, p4, h4⟩ := grid_bound (k := 4) (by norm_num) K τ
  obtain ⟨E5, p5, h5⟩ := grid_bound (k := 5) (by norm_num) K τ
  obtain ⟨E6, p6, h6⟩ := grid_bound (k := 6) (by norm_num) K τ
  refine ⟨τ, E3 + E4 + E5 + E6, by positivity, fun L => ?_⟩
  obtain ⟨τ', hτ'⟩ := exists_col L
  refine ⟨τ'.neg, forSmall_mono (forSmall_pert K L τ τ'.neg) fun δ ε ε' hp k hk3 hk6 => ?_⟩
  rw [Signature.neg_neg'] at hp
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  generalize hπ : pert τ τ'.neg δ ε ε' = π at hp
  have h1 : (numHoles k (points K L τ τ'.neg δ ε ε') : ℝ) ≤ (hls K L π k).card := by
    rw [points, hπ]
    exact_mod_cast numHoles_le hp k
  have h2 : ∑ y ∈ range L, ∑ t ∈ Ico 2 L, pr τ' t (k - 2) 0 0 y ≤ 40 * (L : ℝ) ^ 2 :=
    le_trans (single_le_sum (f := fun j => ∑ y ∈ range L, ∑ t ∈ Ico 2 L, pr τ' t j 0 0 y)
      (fun j _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nonneg _ _ _ _ _ _)
      (mem_range.2 (by omega))) hτ'
  have h7 := mul_le_mul_of_nonneg_left (hτ k hk3 hk6) (sq_nonneg (L : ℝ))
  have h8 := mul_le_mul_of_nonneg_left h2 hK0
  have h9 : ((hls K L π k).card : ℝ) ≤ (L : ℝ) ^ 2 * Gk k K τ + L * (E3 + E4 + E5 + E6) +
      K * ∑ y ∈ range L, ∑ t ∈ Ico 2 L, pr τ' t (k - 2) 0 0 y + K * (12 * (L : ℝ)) ^ 2 := by
    have q3 := mul_nonneg hL p3
    have q4 := mul_nonneg hL p4
    have q5 := mul_nonneg hL p5
    have q6 := mul_nonneg hL p6
    obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    · have := h3 L τ' π hp; linarith
    · have := h4 L τ' π hp; linarith
    · have := h5 L τ' π hp; linarith
    · have := h6 L τ' π hp; linarith
  have e : (L : ℝ) ^ 2 * ((cst k + η) * (K : ℝ) ^ 2) = (cst k + η) * ((K : ℝ) * L) ^ 2 := by ring
  have e' : (K : ℝ) * (12 * (L : ℝ)) ^ 2 = 144 * K * (L : ℝ) ^ 2 := by ring
  rw [← cst_eq hk3 hk6]
  linarith

end Lax219221Proofs
