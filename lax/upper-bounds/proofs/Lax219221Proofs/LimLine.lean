import Lax219221.Constants
import Lax219221.HoleNumbers
import Lax219221.OneLineHoles
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.Signs

/-!
# One-line holes with a fixed number of lattice points, and three-line holes
-/

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (p c)
open Lax219221.HoleNumbers (h)
open Lax219221.PowersOfTwo (B)
open Finset

theorem pr_le (τ : Signature) {t : ℕ} (ht : 0 < t) (j r : ℕ) (n x : ℤ) :
    pr τ t j r n x ≤ 2 ^ (t + 1) := by
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have h := card_holes_P (agree_fn (Kind.next^[r] .F) (τ.restrict x r n) ht') ht' j
  have h2 : ((holes (fn (Kind.next^[r] .F) (τ.restrict x r n) (1 / (12 * ((t : ℤ) : ℝ) + 2))) t).filter
      fun H => H.card = j + 2).card ≤ 2 ^ (t + 1) := by
    classical
    refine (card_filter_le _ _).trans ?_
    unfold holes
    refine (card_filter_le _ _).trans ?_
    rw [card_powerset, Int.card_Icc]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold pr
  rw [← h]
  exact_mod_cast h2

theorem cf_nonneg_r (r j : ℕ) {t : ℕ} (ht : 0 < t) (τ : Signature) : 0 ≤ cf (Kd r) j t := by
  have h := mean_pr τ ht (Λ := t) (Nat.lt_two_pow_self).le j r (R := r + t + 1) (S := t) le_rfl le_rfl
  have h1 : 0 ≤ ∑ x ∈ range (2 ^ (r + t + 1)), ∑ n ∈ range (2 ^ t), pr τ t j r n x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nonneg _ _ _ _ _ _
  rw [h] at h1
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

/-- The number of holes with `j + 2` vertices on the lines with the direction `a`, among `K`
columns, if the first and the last point have the distance `t` on the line. -/
noncomputable def N1 (t j K : ℕ) (τ : Signature) (a : ℕ) : ℝ :=
  ∑ x ∈ range (K - t * a), pr τ t j (vr a) (vn a) x

theorem N1_nonneg (t j K : ℕ) (τ : Signature) (a : ℕ) : 0 ≤ N1 t j K τ a :=
  sum_nonneg fun _ _ => pr_nonneg _ _ _ _ _ _

theorem cast_sub_mul {K t a : ℕ} (h : t * a ≤ K) : ((K - t * a : ℕ) : ℝ) = (K : ℝ) - t * a := by
  rw [Nat.cast_sub h]; push_cast; ring

open Classical in
/-- The average number of holes, as a function of the residue of `a`. -/
noncomputable def Gav (τ : Signature) (t j R₀ R i : ℕ) : ℝ :=
  if i = 0 ∨ R₀ ≤ vr i then 2 ^ (t + 1) else av (2 ^ R) (fun x => pr τ t j (vr i) (vn i) x)

theorem Gav_big {τ : Signature} {t j R₀ R i : ℕ} (h : i = 0 ∨ R₀ ≤ vr i) :
    Gav τ t j R₀ R i = 2 ^ (t + 1) := by unfold Gav; exact if_pos h

theorem Gav_small {τ : Signature} {t j R₀ R i : ℕ} (h : ¬(i = 0 ∨ R₀ ≤ vr i)) :
    Gav τ t j R₀ R i = av (2 ^ R) (fun x => pr τ t j (vr i) (vn i) x) := by unfold Gav; exact if_neg h

theorem Gav_nonneg (τ : Signature) (t j R₀ R i : ℕ) : 0 ≤ Gav τ t j R₀ R i := by
  by_cases h : i = 0 ∨ R₀ ≤ vr i
  · rw [Gav_big h]; positivity
  · rw [Gav_small h]; exact av_nonneg fun _ => pr_nonneg _ _ _ _ _ _

theorem N1_le (τ : Signature) {t : ℕ} (ht : 2 ≤ t) (j : ℕ) {R₀ R : ℕ} (hR : R = R₀ + t + 1)
    {K a : ℕ} (ha : 0 < a) (hta : t * a ≤ K) :
    N1 t j K τ a ≤ ((K : ℝ) - t * a + 2 ^ R) * Gav τ t j R₀ R (a % 2 ^ R) := by
  have e1 := cast_sub_mul hta
  have e2 : (0 : ℝ) ≤ (K : ℝ) - t * a := by rw [← e1]; positivity
  have htt : t ≤ 2 ^ t := (Nat.lt_two_pow_self).le
  by_cases h : R₀ ≤ vr a
  · rw [Gav_big (vr_mod' ha h (by omega))]
    refine (sum_le_card_nsmul _ _ _ fun x _ => pr_le τ (by omega) j _ _ _).trans ?_
    rw [card_range, nsmul_eq_mul, e1]
    exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) < 2 ^ R by positivity])
      (by positivity)
  · obtain ⟨g1, g2⟩ := vr_mod ha (show vr a < R by omega)
    have g3 := vn_mod ha (show vr a + t + 1 ≤ R by omega)
    have g4 : (fun x => pr τ t j (vr a) (vn (a % 2 ^ R)) x) = fun x => pr τ t j (vr a) (vn a) x :=
      funext fun x => (pr_congr (Λ := t) (x := x) (x' := x) τ htt j (vr a)
        (by rw [sub_self]; exact dvd_zero _) g3).symm
    rw [Gav_small (by rw [g2]; omega), g2, g4, N1, ← e1]
    have := (per_x τ htt j (vr a) (vn a) (show vr a + t + 1 ≤ R by omega)).sum_le (by positivity)
      (fun x => pr_nonneg _ _ _ _ _ _) 0 (K - t * a)
    simpa using this

theorem half_pow_sub {R r : ℕ} (h : r < R) :
    (2 : ℝ) ^ (R - 1 - r) = 2 ^ R * (1 / 2) ^ (r + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, R = u + (r + 1) := ⟨R - (r + 1), by omega⟩
  rw [show R - 1 - r = u by omega, hu, pow_add, mul_assoc, ← mul_pow]; norm_num

theorem sum_Gav (τ : Signature) {t : ℕ} (ht : 2 ≤ t) (j : ℕ) {R₀ R r : ℕ} (hR : R = R₀ + t + 1)
    (hr : r < R₀) : ∑ n ∈ range (2 ^ (R - 1 - r)), Gav τ t j R₀ R (2 ^ r * (2 * n + 1)) =
      2 ^ R * ((1 / 2) ^ (r + 1) * cf (Kd r) j t) := by
  have e : ∀ n, Gav τ t j R₀ R (2 ^ r * (2 * n + 1)) = av (2 ^ R) (fun x => pr τ t j r n x) :=
    fun n => by
      have : 0 < 2 ^ r * (2 * n + 1) := by positivity
      rw [Gav_small (by rw [vr_mul]; omega), vr_mul, vn_mul]
  have htt : t ≤ 2 ^ t := (Nat.lt_two_pow_self).le
  simp only [e, av]
  rw [← sum_div, sum_comm, mean_pr τ (by omega) htt j r (R := R) (S := R - 1 - r) (by omega)
    (by omega), half_pow_sub (by omega)]
  push_cast; field_simp

/-- Formula (18), the one-line holes with `t + 1` lattice points. -/
theorem lim_line {t : ℕ} (ht : 2 ≤ t) (j : ℕ) (τ₀ : Signature) :
    Lim (fun K τ => ∑ i ∈ range (K / t), ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) *
      N1 t j K τ (i + 1)) (p * t * lineTerm j t) := by
  have h0 : 0 ≤ cf .F j t := cf_nonneg_r 0 j (by omega) τ₀
  have h1 : 0 ≤ cf .G j t := cf_nonneg_r 1 j (by omega) τ₀
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  refine (lim_one (t := t) (by omega) (μ := 7 / 12 * cf .F j t + 1 / 6 * cf .G j t)
    (add_nonneg (mul_nonneg (by norm_num) h0) (mul_nonneg (by norm_num) h1))
    (N1 t j) fun δ hδ => ?_).mono (fun K τ => le_rfl) (le_of_eq ?_)
  swap
  · rw [lineTerm, if_pos ht]; field_simp; ring
  obtain ⟨R₀, hR₀⟩ := small_half (B := 2 ^ (t + 1)) hδ
  obtain ⟨R, hR⟩ : ∃ R, R = R₀ + t + 1 := ⟨_, rfl⟩
  refine ⟨R, by omega, 2 ^ R, by positivity, fun τ => ⟨Gav τ t j R₀ R, Gav_nonneg τ t j R₀ R,
    fun K a ha hta => N1_le τ ht j hR ha hta, ?_⟩⟩
  refine (sum_residues (R₀ := R₀) (B := 2 ^ (t + 1)) (by omega) (by positivity) fun m => ?_).trans ?_
  · refine le_of_eq (Gav_big ?_)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · left; simp
    · right
      rw [← pow_dvd_iff (by positivity)]; exact Dvd.intro _ rfl
  · have key : ∀ r ∈ range R₀, er r * ∑ n ∈ range (2 ^ (R - 1 - r)),
        Gav τ t j R₀ R (2 ^ r * (2 * n + 1)) =
        2 ^ R * (er r * (1 / 2) ^ (r + 1) * (if r % 2 = 0 then cf .F j t else cf .G j t)) := by
      intro r hr
      have e3 : cf (Kd r) j t = if r % 2 = 0 then cf .F j t else cf .G j t := by
        unfold Kd; split_ifs <;> rfl
      rw [sum_Gav τ ht j hR (mem_range.1 hr), e3]; ring
    rw [sum_congr rfl key, ← mul_sum]
    have h3 := sum_er h0 h1 R₀
    have h4 : (0 : ℝ) < 2 ^ R := by positivity
    linarith [mul_le_mul_of_nonneg_left h3 h4.le, mul_le_mul_of_nonneg_left hR₀ h4.le]

/-! ### Three-line holes -/

/-- The number of positions with prescribed signs. -/
theorem count_signs (τ : Signature) (ε : ℕ → ℤ) (hε : ∀ l, ε l = 1 ∨ ε l = -1) {R : ℕ}
    {Λ : Finset ℕ} (hΛ : Λ ⊆ range R) (c : ℤ) (n : ℕ) :
    ((((range n).filter fun x : ℕ => ∀ l ∈ Λ, τ.s l (c + x) = ε l).card : ℕ) : ℝ) ≤
      (n + 2 ^ R) * (1 / 2) ^ Λ.card := by
  have h := (per_ind τ ε hΛ).sum_le (by positivity) (ind_nonneg _) c n
  rw [av_ind τ ε hε hΛ] at h
  push_cast at h
  refine le_trans (le_of_eq ?_) h
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  unfold ind
  by_cases h : ∀ l ∈ Λ, τ.s l (c + x) = ε l
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- The number of positions of a three-line hole whose longest side has the horizontal
length `2 e`. -/
noncomputable def N3 (s s' : ℤ) (K : ℕ) (τ : Signature) (e : ℕ) : ℝ :=
  if e % 2 = 0 then
    ((((range (K - 2 * e)).filter fun x : ℕ => τ.s 0 x = s ∧ τ.s (vr e) x = s').card : ℕ) : ℝ)
  else 0

theorem N3_nonneg (s s' : ℤ) (K : ℕ) (τ : Signature) (e : ℕ) : 0 ≤ N3 s s' K τ e := by
  unfold N3; split_ifs <;> positivity

theorem sum_half (n : ℕ) : ∑ r ∈ range n, (if r = 0 then 0 else (1 / 2 : ℝ) ^ (r + 1)) ≤ 1 / 2 := by
  have key : ∀ n : ℕ, ∑ r ∈ range (n + 1), (if r = 0 then 0 else (1 / 2 : ℝ) ^ (r + 1)) =
      1 / 2 - (1 / 2) ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, if_neg (by omega), pow_succ (1 / 2 : ℝ) (n + 1)]; ring
  cases n with
  | zero => norm_num
  | succ n => rw [key]; linarith [show (0 : ℝ) < (1 / 2) ^ (n + 1) by positivity]

theorem lim_three {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
    Lim (fun K τ => ∑ i ∈ range (K / 2), ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) *
      N3 s s' K τ (i + 1)) (p / 24) := by
  refine (lim_one (t := 2) (by omega) (μ := 1 / 16) (by positivity)
    (N3 s s') fun δ hδ => ?_).mono (fun K τ => le_rfl) (le_of_eq (by push_cast; ring))
  obtain ⟨R₀, hR₀⟩ := small_half (B := 1) hδ
  refine ⟨R₀ + 1, by omega, 2 ^ (R₀ + 1), by positivity, fun τ => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = R₀ + 1 := ⟨_, rfl⟩
  rw [← hR]
  let G : ℕ → ℝ := fun i => if i % 2 = 1 then 0 else if i = 0 ∨ R₀ ≤ vr i then 1 else 1 / 4
  have G1 : ∀ i, G i ≤ 1 := fun i => by simp only [G]; split_ifs <;> norm_num
  refine ⟨G, fun i => ?_, fun K a ha hta => ?_, ?_⟩
  · simp only [G]; split_ifs <;> norm_num
  · have e1 := cast_sub_mul hta
    have e2 : (0 : ℝ) ≤ (K : ℝ) - (2 : ℕ) * a := by rw [← e1]; positivity
    have par : a % 2 ^ R % 2 = a % 2 := Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    unfold N3
    by_cases hp : a % 2 = 0
    · rw [if_pos hp]
      by_cases h : R₀ ≤ vr a
      · have : G (a % 2 ^ R) = 1 := by
          simp only [G]; rw [if_neg (by omega), if_pos (vr_mod' ha h (by omega))]
        rw [this, mul_one]
        have h1 := card_filter_le (range (K - 2 * a)) fun x : ℕ => τ.s 0 x = s ∧ τ.s (vr a) x = s'
        rw [card_range] at h1
        have h2 : ((((range (K - 2 * a)).filter fun x : ℕ =>
            τ.s 0 x = s ∧ τ.s (vr a) x = s').card : ℕ) : ℝ) ≤ ((K - 2 * a : ℕ) : ℝ) := by
          exact_mod_cast h1
        linarith [show (0 : ℝ) < 2 ^ R by positivity]
      · obtain ⟨g1, g2⟩ := vr_mod ha (show vr a < R by omega)
        have g4 := vr_even hp ha
        have : G (a % 2 ^ R) = 1 / 4 := by
          simp only [G]; rw [if_neg (by omega), if_neg (by rw [g2]; omega)]
        rw [this, ← e1]
        have h1 := count_signs τ (fun l => if l = 0 then s else s') (fun l => by split_ifs <;> assumption)
          (R := R) (Λ := {0, vr a}) (by
            intro l hl
            simp only [mem_insert, mem_singleton] at hl
            rw [mem_range]; omega) 0 (K - 2 * a)
        rw [card_pair (by omega)] at h1
        refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (by norm_num)))
        congr 2
        ext x
        simp only [mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, if_pos, zero_add,
          if_neg (show ¬vr a = 0 by omega)]
    · rw [if_neg hp]
      have : G (a % 2 ^ R) = 0 := by simp only [G]; rw [if_pos (by omega)]
      rw [this, mul_zero]
  · refine (sum_residues (R₀ := R₀) (B := 1) (by omega) zero_le_one fun m => G1 _).trans ?_
    have key : ∀ r ∈ range R₀, er r * ∑ n ∈ range (2 ^ (R - 1 - r)), G (2 ^ r * (2 * n + 1)) =
        2 ^ R * (1 / 8) * (if r = 0 then 0 else (1 / 2 : ℝ) ^ (r + 1)) := by
      intro r hr
      have hr := mem_range.1 hr
      by_cases h0 : r = 0
      · subst h0
        have e : ∀ n, G (2 ^ 0 * (2 * n + 1)) = 0 := fun n => by
          simp only [G]; rw [if_pos (by omega)]
        simp only [e]; simp
      · have e : ∀ n, G (2 ^ r * (2 * n + 1)) = 1 / 4 := fun n => by
          have : 0 < 2 ^ r * (2 * n + 1) := by positivity
          have h2 : 2 ∣ 2 ^ r * (2 * n + 1) := (dvd_pow_self 2 h0).mul_right _
          simp only [G]
          rw [vr_mul, if_neg (by omega), if_neg (by omega)]
        simp only [e]
        rw [sum_const, card_range, nsmul_eq_mul, if_neg h0, er, if_neg h0]
        have e4 : (2 : ℝ) ^ (R - 1 - r) = 2 ^ R * (1 / 2) ^ (r + 1) := by
          obtain ⟨u, hu⟩ : ∃ u, R = u + (r + 1) := ⟨R - (r + 1), by omega⟩
          rw [show R - 1 - r = u by omega, hu, pow_add, mul_assoc, ← mul_pow]; norm_num
        push_cast; rw [e4]; ring
    rw [sum_congr rfl key, ← mul_sum]
    have h3 := sum_half R₀
    have h4 : (0 : ℝ) < 2 ^ R := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4.le, mul_le_mul_of_nonneg_left hR₀ h4.le]

end Lax219221Proofs
