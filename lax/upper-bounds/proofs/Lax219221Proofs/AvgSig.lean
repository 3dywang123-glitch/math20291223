import Lax219221.HoleNumbers
import Lax219221.OneLineHoles
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.LimLine
import Lax219221Proofs.Euler

/-!
# Choice of the signature

The one-line holes with many lattice points on the line are not bounded for every signature.
Averaging over the signatures `τ^{c,2m+1}` shows that there are signatures for which their number is
small.
-/

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.HoleNumbers (h)
open Finset

attribute [local irreducible] cf

/-- An example of a signature. -/
def Signature.std : Signature where
  s l i := (-1) ^ (i / 2 ^ l).natAbs
  sign l i := neg_one_pow_eq_or ℤ _
  anti l i := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by positivity)]
    rcases Int.even_or_odd (i / 2 ^ l) with h | h
    · rw [(Int.natAbs_even.2 h).neg_one_pow, (Int.natAbs_odd.2 (h.add_one)).neg_one_pow]
    · rw [(Int.natAbs_odd.2 h).neg_one_pow, (Int.natAbs_even.2 (h.add_one)).neg_one_pow]; rfl

theorem cf_nonneg (r j : ℕ) {t : ℕ} (ht : 0 < t) : 0 ≤ cf (Kd r) j t :=
  cf_nonneg_r r j ht Signature.std

theorem cf_F_nonneg (j : ℕ) {t : ℕ} (ht : 0 < t) : 0 ≤ cf .F j t := cf_nonneg 0 j ht

theorem cf_G_nonneg (j : ℕ) {t : ℕ} (ht : 0 < t) : 0 ≤ cf .G j t := cf_nonneg 1 j ht

theorem restrict_restrict (τ : Signature) (c x m n : ℤ) (r : ℕ) :
    (τ.restrict c 0 m).restrict x r n =
      τ.restrict (c + x * (2 * m + 1)) r ((2 * n + 1) * m + n) := by
  ext l i
  simp only [Signature.restrict, zero_add]
  congr 1; ring

theorem pr_restrict (τ : Signature) (t j r : ℕ) (c x m n : ℤ) :
    pr (τ.restrict c 0 m) t j r n x = pr τ t j r ((2 * n + 1) * m + n) (c + x * (2 * m + 1)) := by
  unfold pr; rw [restrict_restrict]

/-- The average over the family `τ^{c,2m+1}`. -/
theorem mean_family (τ : Signature) {t Λ : ℕ} (ht : 0 < t) (hΛ : t ≤ 2 ^ Λ) (j r n : ℕ) (x : ℤ)
    {Q : ℕ} (hQ : r + Λ + 1 ≤ Q) :
    ∑ c ∈ range (2 ^ Q), ∑ m ∈ range (2 ^ Q), pr (τ.restrict c 0 m) t j r n x =
      2 ^ Q * 2 ^ Q * cf (Kd r) j t := by
  simp only [pr_restrict]
  rw [sum_comm]
  have e1 : ∀ m : ℕ, ∑ c ∈ range (2 ^ Q), pr τ t j r ((2 * n + 1) * m + n) (c + x * (2 * m + 1)) =
      ∑ c ∈ range (2 ^ Q), pr τ t j r ((2 * n + 1) * m + n) c := fun m => by
    rw [← (per_x τ hΛ j r ((2 * n + 1) * m + n) hQ).sum_shift (x * (2 * m + 1))]
    exact sum_congr rfl fun c _ => congrArg _ (add_comm _ _)
  simp only [e1]
  rw [sum_comm, ← mean_pr τ ht hΛ j r hQ (show Λ ≤ Q by omega)]
  refine sum_congr rfl fun c _ => ?_
  have p1 := per_n τ hΛ j r c (show Λ ≤ Q by omega)
  have p2 : Per (2 ^ Q) fun m => pr τ t j r (m + n) c := fun m => by
    simp only; rw [add_right_comm]; exact p1 (m + n)
  have h1 := p2.sum_mul_left (u := 2 * n + 1) (Nat.Coprime.pow_right _ (by simp))
  have h2 := p1.sum_shift n
  push_cast at h1
  rw [h1, ← h2]
  exact sum_congr rfl fun m _ => by simp only [add_comm]

/-- The average of `Φ` over the family is at most `e`. -/
def MeanLe (Φ : Signature → ℝ) (e : ℝ) : Prop :=
  ∀ τ : Signature, ∃ Q₀, ∀ Q ≥ Q₀, ∑ c ∈ range (2 ^ Q), ∑ m ∈ range (2 ^ Q),
    Φ (τ.restrict c 0 m) ≤ 2 ^ Q * 2 ^ Q * e

theorem MeanLe.exists_le {Φ : Signature → ℝ} {e : ℝ} (h : MeanLe Φ e) : ∃ τ, Φ τ ≤ e := by
  obtain ⟨Q, hQ⟩ := h Signature.std
  have h1 := hQ Q le_rfl
  by_contra hc
  push Not at hc
  have h2 : ∑ c ∈ range (2 ^ Q), ∑ m ∈ range (2 ^ Q), e <
      ∑ c ∈ range (2 ^ Q), ∑ m ∈ range (2 ^ Q), Φ (Signature.std.restrict c 0 m) := by
    have ne : (range (2 ^ Q)).Nonempty := ⟨0, mem_range.2 (by positivity)⟩
    exact sum_lt_sum_of_nonempty ne fun c _ => sum_lt_sum_of_nonempty ne fun m _ => hc _
  simp only [sum_const, card_range, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

theorem meanLe_pr {t : ℕ} (ht : 0 < t) (j r n : ℕ) (x : ℤ) :
    MeanLe (fun τ => pr τ t j r n x) (cf (Kd r) j t) := fun τ =>
  ⟨r + t + 1, fun _ hQ => (mean_family τ ht (Nat.lt_two_pow_self).le j r n x hQ).le⟩

theorem MeanLe.sum {ι : Type*} (I : Finset ι) {Φ : ι → Signature → ℝ} {e : ι → ℝ}
    (h : ∀ i ∈ I, MeanLe (Φ i) (e i)) : MeanLe (fun τ => ∑ i ∈ I, Φ i τ) (∑ i ∈ I, e i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact fun τ => ⟨0, fun Q _ => by simp⟩
  | insert i I hi ih =>
    intro τ
    obtain ⟨a, ha⟩ := h i (mem_insert_self _ _) τ
    obtain ⟨b, hb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj)) τ
    refine ⟨max a b, fun Q hQ => ?_⟩
    simp only [sum_insert hi, sum_add_distrib]
    have := ha Q (le_trans (le_max_left _ _) hQ)
    have := hb Q (le_trans (le_max_right _ _) hQ)
    linarith

theorem MeanLe.mul {Φ : Signature → ℝ} {e a : ℝ} (h : MeanLe Φ e) (ha : 0 ≤ a) :
    MeanLe (fun τ => a * Φ τ) (a * e) := by
  intro τ
  obtain ⟨Q₀, hQ⟩ := h τ
  refine ⟨Q₀, fun Q h => ?_⟩
  simp only [← mul_sum]
  have := mul_le_mul_of_nonneg_left (hQ Q h) ha
  linarith

/-! ### Lines in the directions with `a > 0` -/

/-- `E_t(1)` for both types. -/
noncomputable def bE (t : ℕ) : ℝ := ∑ j ∈ range 5, (cf .F j t + cf .G j t)

theorem bE_nonneg {t : ℕ} (ht : 0 < t) : 0 ≤ bE t :=
  sum_nonneg fun j _ => add_nonneg (cf_F_nonneg j ht) (cf_G_nonneg j ht)

theorem summable_line {j : ℕ} (hj : j < 5) : Summable (lineTerm j) := by
  interval_cases j
  · have : lineTerm 0 = zz := funext lineTerm_zero
    rw [this]; exact hasSum_zz.summable
  · exact summable_line_one
  · exact hasSum_line_two.summable
  · exact hasSum_line_three.summable
  · exact summable_line_four

theorem lineTerm_nonneg (j t : ℕ) : 0 ≤ lineTerm j t := by
  unfold lineTerm
  split_ifs with h
  · have := cf_F_nonneg j (show 0 < t by omega)
    have := cf_G_nonneg j (show 0 < t by omega)
    positivity
  · exact le_rfl

/-- The terms of the series which bounds the tail. -/
noncomputable def tE (t : ℕ) : ℝ := if 2 ≤ t then bE t / (t : ℝ) ^ 2 else 0

theorem tE_nonneg (t : ℕ) : 0 ≤ tE t := by
  unfold tE; split_ifs with h
  · exact div_nonneg (bE_nonneg (by omega)) (by positivity)
  · exact le_rfl

theorem summable_tE : Summable tE := by
  have h : Summable fun t => 9 / 2 * ∑ j ∈ range 5, lineTerm j t :=
    (summable_sum fun j hj => summable_line (mem_range.1 hj)).mul_left _
  refine Summable.of_nonneg_of_le tE_nonneg (fun t => ?_) h
  unfold tE lineTerm bE
  split_ifs with ht
  · rw [sum_div, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h1 := cf_F_nonneg j (show 0 < t by omega)
    have h2 := cf_G_nonneg j (show 0 < t by omega)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp

/-- The one-line holes with `t + 1` lattice points on the line, for `t` in the set `S`. -/
noncomputable def gS (S : Finset ℕ) (K : ℕ) (τ : Signature) (j : ℕ) : ℝ :=
  ∑ t ∈ S, 1 / (t : ℝ) *
    ∑ i ∈ range (K / t), ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) * N1 t j K τ (i + 1)

theorem gS_nonneg (S : Finset ℕ) (K : ℕ) (τ : Signature) (j : ℕ) : 0 ≤ gS S K τ j :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (N1_nonneg _ _ _ _ _))

theorem tot_div_le (i : ℕ) : ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (by positivity)

/-- There is a signature with few one-line holes with a long line. -/
theorem exists_tail (S : Finset ℕ) (hS : ∀ t ∈ S, 2 ≤ t) (K : ℕ) :
    ∃ τ, ∑ j ∈ range 5, gS S K τ j ≤ (∑ t ∈ S, tE t) * (K : ℝ) ^ 2 := by
  have h : MeanLe (fun τ => ∑ j ∈ range 5, gS S K τ j) (∑ j ∈ range 5, ∑ t ∈ S, 1 / (t : ℝ) *
      ∑ i ∈ range (K / t), ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) *
        ∑ x ∈ range (K - t * (i + 1)), cf (Kd (vr (i + 1))) j t) := by
    refine MeanLe.sum _ fun j _ => MeanLe.sum _ fun t ht => MeanLe.mul (MeanLe.sum _ fun i _ =>
      MeanLe.mul (MeanLe.sum _ fun x _ => ?_) (by positivity)) (by positivity)
    exact meanLe_pr (by have := hS t ht; omega) j _ _ _
  obtain ⟨τ, hτ⟩ := h.exists_le
  refine ⟨τ, hτ.trans ?_⟩
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun t ht => ?_
  have h2 := hS t ht
  have t0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have key : ∀ j, 1 / (t : ℝ) * ∑ i ∈ range (K / t), ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) *
      ∑ x ∈ range (K - t * (i + 1)), cf (Kd (vr (i + 1))) j t ≤
      (cf .F j t + cf .G j t) / (t : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
    intro j
    have c1 := cf_F_nonneg j (show 0 < t by omega)
    have c2 := cf_G_nonneg j (show 0 < t by omega)
    have h3 : ∀ i ∈ range (K / t), ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) *
        ∑ x ∈ range (K - t * (i + 1)), cf (Kd (vr (i + 1))) j t ≤ K * (cf .F j t + cf .G j t) := by
      intro i _
      have h4 : cf (Kd (vr (i + 1))) j t ≤ cf .F j t + cf .G j t := by
        unfold Kd; split_ifs <;> linarith
      have h5 := cf_nonneg (vr (i + 1)) j (show 0 < t by omega)
      rw [sum_const, card_range, nsmul_eq_mul]
      have h6 : ((K - t * (i + 1) : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le _ _
      have h7 : ((K - t * (i + 1) : ℕ) : ℝ) * cf (Kd (vr (i + 1))) j t ≤
          K * (cf .F j t + cf .G j t) := mul_le_mul h6 h4 h5 (by positivity)
      have h8 : 0 ≤ ((K - t * (i + 1) : ℕ) : ℝ) * cf (Kd (vr (i + 1))) j t := by positivity
      exact (mul_le_of_le_one_left h8 (tot_div_le i)).trans h7
    have h9 := sum_le_sum h3
    rw [sum_const, card_range, nsmul_eq_mul] at h9
    have h10 : ((K / t : ℕ) : ℝ) ≤ K / t := Nat.cast_div_le
    have h11 : 0 ≤ (K : ℝ) * (cf .F j t + cf .G j t) := by positivity
    have h12 := h9.trans (mul_le_mul_of_nonneg_right h10 h11)
    refine (mul_le_mul_of_nonneg_left h12 (by positivity)).trans (le_of_eq ?_)
    field_simp
  refine (sum_le_sum fun j _ => key j).trans (le_of_eq ?_)
  rw [← sum_mul, ← sum_div, tE, if_pos h2, bE]

/-! ### Vertical lines -/

theorem sum_pow_lt (L N : ℕ) : ∑ n ∈ range N, (if 2 ^ (n + 1) < L then 2 ^ (n + 1) else 0) ≤
    min (2 ^ (N + 1)) (2 * L) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have e : 2 ^ (N + 1 + 1) = 2 * 2 ^ (N + 1) := pow_succ' _ _
    split_ifs with h <;> omega

open Classical in
theorem sum_cf_le (t : ℕ) (ht : 2 ≤ t) : ∑ j ∈ range 5, cf .F j t ≤
    32 + if ∃ n, 2 ^ (n + 1) = t then 4 * (t : ℝ) else 0 := by
  obtain ⟨e0, e2, e3⟩ := cf_euler (K := .F) (by simp) ht
  simp only [sum_range_succ, sum_range_zero, e0, e2, e3]
  rcases pow_or_NP ht with ⟨n, rfl⟩ | h
  · rw [if_pos ⟨n, rfl⟩, dd_pow, cf_pow, cf_pow]
    have h1 := (cp_bd_one n).1.2
    have h2 := (cp_bd_four n).1.2
    have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    push_cast
    rw [pow_succ]
    linarith
  · have h1 := (abs_le.1 (cf_bd .F (by simp) 1 (Or.inl rfl) t h)).2
    have h2 := (abs_le.1 (cf_bd .F (by simp) 4 (Or.inr rfl) t h)).2
    have hn : ¬∃ n, 2 ^ (n + 1) = t := fun ⟨n, hn⟩ => h.2 (n + 1) hn.symm
    have h3 : dd t = 0 := by unfold dd; exact if_neg hn
    rw [if_neg hn, h3]
    linarith

theorem sum_cf_all (L : ℕ) : ∑ t ∈ Ico 2 L, ∑ j ∈ range 5, cf .F j t ≤ 40 * L := by
  classical
  refine (sum_le_sum fun t ht => sum_cf_le t (mem_Ico.1 ht).1).trans ?_
  rw [sum_add_distrib]
  have h1 : ∑ _t ∈ Ico 2 L, (32 : ℝ) ≤ 32 * L := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ _) (by norm_num)
  have h2 : ∑ t ∈ Ico 2 L, (if ∃ n, 2 ^ (n + 1) = t then 4 * (t : ℝ) else 0) ≤ 8 * L := by
    rw [← sum_filter]
    have sub : (Ico 2 L).filter (fun t => ∃ n, 2 ^ (n + 1) = t) ⊆
        ((range L).filter fun n => 2 ^ (n + 1) < L).image fun n => 2 ^ (n + 1) := by
      intro t ht
      obtain ⟨h1, n, rfl⟩ := mem_filter.1 ht
      have h2 := (mem_Ico.1 h1).2
      have h3 := Nat.lt_two_pow_self (n := n + 1)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), h2⟩)
    refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans ?_
    rw [sum_image fun a _ b _ h => by simpa using Nat.pow_right_injective le_rfl h, sum_filter]
    have h3 := (sum_pow_lt L L).trans (min_le_right _ _)
    have h4 : ((∑ n ∈ range L, (if 2 ^ (n + 1) < L then 2 ^ (n + 1) else 0) : ℕ) : ℝ) ≤
        ((2 * L : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    have h5 : ∑ n ∈ range L, (if 2 ^ (n + 1) < L then 4 * (((2 ^ (n + 1) : ℕ) : ℕ) : ℝ) else 0) =
        4 * ∑ n ∈ range L, (if 2 ^ (n + 1) < L then (2 : ℝ) ^ (n + 1) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      split_ifs
      · push_cast; rfl
      · simp
    rw [h5]; linarith
  linarith

/-- There is a signature with few holes on the vertical lines. -/
theorem exists_col (L : ℕ) : ∃ τ, ∑ j ∈ range 5, ∑ y ∈ range L, ∑ t ∈ Ico 2 L,
    pr τ t j 0 0 y ≤ 40 * (L : ℝ) ^ 2 := by
  have h : MeanLe (fun τ => ∑ j ∈ range 5, ∑ y ∈ range L, ∑ t ∈ Ico 2 L, pr τ t j 0 0 y)
      (∑ j ∈ range 5, ∑ y ∈ range L, ∑ t ∈ Ico 2 L, cf .F j t) :=
    MeanLe.sum _ fun j _ => MeanLe.sum _ fun y _ => MeanLe.sum _ fun t ht =>
      meanLe_pr (by have := (mem_Ico.1 ht).1; omega) j 0 0 _
  obtain ⟨τ, hτ⟩ := h.exists_le
  refine ⟨τ, hτ.trans ?_⟩
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  rw [sum_comm]
  have := mul_le_mul_of_nonneg_left (sum_cf_all L) (show (0 : ℝ) ≤ L by positivity)
  linarith

end Lax219221Proofs
