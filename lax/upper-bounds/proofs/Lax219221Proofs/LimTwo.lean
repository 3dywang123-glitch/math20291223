import Lax219221.Constants
import Lax219221.HoleNumbers
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.Fiber
import Lax219221Proofs.TwoLine

/-!
# Two-line holes

`g2 K τ c c'` is the sum over the first coordinates of all two-line holes with the codes `c`, `c'`
of the reciprocal of the width. `lim_two` is the asymptotic formula, and `g2_le` is a bound which
allows to sum over all codes.
-/

namespace Lax219221Proofs

open Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (p c)
open Lax219221.HoleNumbers (h)
open Lax219221.PowersOfTwo (B)
open Finset Filter Topology

/-- The length of a chain with the code `c`. -/
def sn : ℕ → ℕ
  | 0 => 0
  | c + 1 => 2 ^ c

theorem sp_eq (c : ℕ) : sp c = sn c := by cases c <;> simp [sp, sn]

/-- The width of a two-line hole. -/
def wd (c c' a : ℕ) (a' : ℤ) : ℤ := max ((sn c : ℤ) * a) (a' + sn c' * a) - min 0 a'

theorem wd_ge (c c' a : ℕ) (a' : ℤ) : ((max (sn c) (sn c') * a : ℕ) : ℤ) ≤ wd c c' a a' := by
  unfold wd
  rcases le_total (sn c) (sn c') with h | h
  · rw [max_eq_right h]; push_cast; omega
  · rw [max_eq_left h]; push_cast; omega

theorem two_le_max {c c' : ℕ} (h : ¬(c ≤ 1 ∧ c' ≤ 1)) : 2 ≤ max (sn c) (sn c') := by
  have key : ∀ {c : ℕ}, 2 ≤ c → 2 ≤ sn c := fun {c} hc => by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 + 1 := ⟨c - 2, by omega⟩
    simp only [sn, pow_succ]
    have := Nat.one_le_two_pow (n := d); omega
  rcases (by omega : 2 ≤ c ∨ 2 ≤ c') with h | h
  · exact (key h).trans (le_max_left _ _)
  · exact (key h).trans (le_max_right _ _)

/-- The first coordinates of the direction and of the vector between the lines. -/
noncomputable def I2 (K c c' : ℕ) : Finset (ℕ × ℤ) :=
  (Icc 1 K ×ˢ Ioo (-(K : ℤ)) K).filter fun q => wd c c' q.1 q.2 < K ∧ Int.gcd q.1 q.2 = 1

/-- The number of positions with the right signs. -/
noncomputable def xc (K : ℕ) (τ : Signature) (c c' a : ℕ) (a' : ℤ) : ℕ :=
  ((Ico (-min 0 a') (K - max ((sn c : ℤ) * a) (a' + sn c' * a))).filter fun x =>
    Q2 τ c c' (vr a) x (x + a')).card

noncomputable def g2 (K : ℕ) (τ : Signature) (c c' : ℕ) : ℝ :=
  ∑ q ∈ I2 K c c', (xc K τ c c' q.1 q.2 : ℝ) / ((wd c c' q.1 q.2).toNat : ℝ)

theorem g2_nonneg (K : ℕ) (τ : Signature) (c c' : ℕ) : 0 ≤ g2 K τ c c' :=
  sum_nonneg fun _ _ => by positivity

variable {K : ℕ} {τ : Signature} {c c' : ℕ}

theorem I2_width (h : ¬(c ≤ 1 ∧ c' ≤ 1)) {q : ℕ × ℤ} (hq : q ∈ I2 K c c') :
    1 ≤ q.1 ∧ Int.gcd q.1 q.2 = 1 ∧ max (sn c) (sn c') * q.1 ≤ (wd c c' q.1 q.2).toNat ∧
      1 ≤ (wd c c' q.1 q.2).toNat ∧ (wd c c' q.1 q.2).toNat < K ∧
      ((wd c c' q.1 q.2).toNat : ℤ) = wd c c' q.1 q.2 := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
  have h4 := (mem_Icc.1 (mem_product.1 h1).1).1
  have h5 := wd_ge c c' q.1 q.2
  have h6 : 2 * 1 ≤ max (sn c) (sn c') * q.1 := Nat.mul_le_mul (two_le_max h) h4
  refine ⟨h4, h3, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The positions, for a direction `a` with small `v₂(a)`. -/
theorem xc_le {R₀ R a : ℕ} {a' : ℤ} (hR0 : R₀ < R) (h1 : R₀ + (c - 1) ≤ R) (h2 : R₀ + (c' - 1) ≤ R)
    (hw : wd c c' a a' < K) :
    (xc K τ c c' a a' : ℝ) ≤ ((K : ℝ) - ((wd c c' a a' : ℤ) : ℝ) + 2 ^ R) * Fr τ c c' R₀ R a a' := by
  have hw' : ((wd c c' a a' : ℤ) : ℝ) < K := by exact_mod_cast hw
  have len : (((K - max ((sn c : ℤ) * a) (a' + sn c' * a) : ℤ) : ℝ) - ((-min 0 a' : ℤ) : ℝ)) =
      (K : ℝ) - ((wd c c' a a' : ℤ) : ℝ) := by unfold wd; push_cast; ring
  unfold Fr
  by_cases h : R₀ ≤ vr a
  · rw [if_pos h, mul_one]
    have e : ((K - max ((sn c : ℤ) * a) (a' + sn c' * a)) - (-min 0 a')).toNat =
        ((K : ℤ) - wd c c' a a').toNat := by unfold wd; congr 1; ring
    have h3 : xc K τ c c' a a' ≤ ((K : ℤ) - wd c c' a a').toNat := by
      unfold xc
      refine (card_filter_le _ _).trans ?_
      rw [Int.card_Ico, e]
    have h4 : (((((K : ℤ) - wd c c' a a').toNat : ℕ) : ℤ) : ℝ) = (K : ℝ) - ((wd c c' a a' : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have h5 : (xc K τ c c' a a' : ℝ) ≤ ((((K : ℤ) - wd c c' a a').toNat : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [Int.cast_natCast] at h4
    rw [h4] at h5
    linarith [show (0 : ℝ) < 2 ^ R by positivity]
  · rw [if_neg h]
    have per : Per (2 ^ R) (ind fun x => Q2 τ c c' (vr a) x (x + a')) := fun x => by
      rw [ind_Q2, ind_Q2, per_sg τ (by omega) 1 x, add_right_comm, per_sg τ (by omega) (-1) (x + a')]
    have := per.sum_le' (T := Ico (-min 0 a') (K - max ((sn c : ℤ) * a) (a' + sn c' * a)))
      (by positivity) (ind_nonneg _) subset_rfl (le_of_eq len) (by linarith)
    push_cast at this
    refine le_trans (le_of_eq ?_) this
    unfold xc
    rw [card_filter]; push_cast
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Q2 τ c c' (vr a) x (x + a')
    · rw [if_pos hx, ind_pos (A := fun x => Q2 τ c c' (vr a) x (x + a')) hx]
    · rw [if_neg hx, ind_neg (A := fun x => Q2 τ c c' (vr a) x (x + a')) hx]

/-- The vectors `a'` which belong to the direction `a` and to a width `≤ j`. -/
noncomputable def Ta (K c c' j a : ℕ) : Finset ℤ :=
  (((I2 K c c').filter fun q => (wd c c' q.1 q.2).toNat ≤ j).filter fun q => q.1 = a).image Prod.snd

theorem mem_Ta (h : ¬(c ≤ 1 ∧ c' ≤ 1)) {j a : ℕ} {a' : ℤ} (h' : a' ∈ Ta K c c' j a) :
    Int.gcd a a' = 1 ∧ a' ∈ Ico ((sn c : ℤ) * a - j) (j - sn c' * a + 1) := by
  obtain ⟨q, hq, rfl⟩ := mem_image.1 h'
  obtain ⟨hq1, rfl⟩ := mem_filter.1 hq
  obtain ⟨hq2, h3⟩ := mem_filter.1 hq1
  obtain ⟨-, h4, -, -, -, h5⟩ := I2_width h hq2
  refine ⟨h4, mem_Ico.2 ?_⟩
  have h6 : wd c c' q.1 q.2 ≤ j := by omega
  unfold wd at h6
  constructor <;> omega

/-- A sum over the pairs with a width `≤ j`, arranged by the direction. -/
theorem sum_dir (h : ¬(c ≤ 1 ∧ c' ≤ 1)) (F : ℕ → ℤ → ℝ) (j : ℕ) :
    ∑ q ∈ (I2 K c c').filter (fun q => (wd c c' q.1 q.2).toNat ≤ j), F q.1 q.2 =
      ∑ i ∈ range (j / max (sn c) (sn c')), ∑ a' ∈ Ta K c c' j (i + 1), F (i + 1) a' := by
  have pos : 0 < max (sn c) (sn c') := by have := two_le_max h; omega
  rw [← sum_fiberwise_of_maps_to (g := fun q : ℕ × ℤ => q.1 - 1)
    (t := range (j / max (sn c) (sn c'))) fun q hq => ?_]
  · refine sum_congr rfl fun i _ => ?_
    unfold Ta
    rw [sum_image]
    · refine sum_congr ?_ fun q hq => ?_
      · ext q
        simp only [mem_filter]
        refine and_congr_right fun hq => ?_
        have := (I2_width h hq.1).1; omega
      · rw [(mem_filter.1 hq).2]
    · intro q hq q' hq' e
      have a := (mem_filter.1 (mem_coe.1 hq)).2
      have b := (mem_filter.1 (mem_coe.1 hq')).2
      exact Prod.ext (a.trans b.symm) e
  · obtain ⟨hq, h3⟩ := mem_filter.1 hq
    obtain ⟨h4, -, h5, -⟩ := I2_width h hq
    have : q.1 ≤ j / max (sn c) (sn c') :=
      (Nat.le_div_iff_mul_le pos).2 (by rw [mul_comm]; exact h5.trans h3)
    rw [mem_range]; omega

/-- A function of the residue, as a periodic function on the integers. -/
theorem res_fun {G : ℕ → ℝ} (hG : ∀ i, 0 ≤ G i) {R : ℕ} (hR : 1 ≤ R) :
    ∃ f : ℤ → ℝ, Per (2 ^ R) f ∧ (∀ x, 0 ≤ f x) ∧ (∀ a : ℕ, f a = e₂ a * G (a % 2 ^ R)) ∧
      av (2 ^ R) f = (∑ i ∈ range (2 ^ R), e₂ i * G i) / 2 ^ R := by
  have hfa : ∀ a : ℕ, e₂ ((a : ℤ) % 2 ^ R).toNat * G ((a : ℤ) % 2 ^ R).toNat =
      e₂ a * G (a % 2 ^ R) := fun a => by
    have e : ((a : ℤ) % 2 ^ R).toNat = a % 2 ^ R := by
      have : ((a : ℤ) % 2 ^ R) = ((a % 2 ^ R : ℕ) : ℤ) := by push_cast; rfl
      rw [this, Int.toNat_natCast]
    have e' : e₂ (a % 2 ^ R) = e₂ a := by
      unfold e₂; rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
    rw [e, e']
  refine ⟨fun a => e₂ (a % 2 ^ R).toNat * G (a % 2 ^ R).toNat, fun x => by simp,
    fun x => mul_nonneg (e₂_bd _).1 (hG _), hfa, ?_⟩
  rw [av]
  push_cast
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [hfa, Nat.mod_eq_of_lt (mem_range.1 hi)]

theorem omega_half (s s' : ℝ) (h : 0 < max s s') :
    2 / max s s' - (s + s') / (2 * max s s' ^ 2) = omega s s' / 2 := by
  unfold omega
  have : s + s' = max s s' + min s s' := (max_add_min s s').symm
  rw [this]; field_simp; ring

theorem mean_G2 (c c' : ℕ) {R₀ R : ℕ} (h : R₀ ≤ R) :
    ∑ i ∈ range (2 ^ R), e₂ i * G2 c c' R₀ i ≤
      (3 / 4 * ((1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1)) + 2 * (1 / 2) ^ R₀) * 2 ^ R := by
  have hl : (0 : ℝ) ≤ (1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1) := by positivity
  refine (sum_residues (R₀ := R₀) (B := 2) h (by norm_num) fun m => ?_).trans ?_
  · unfold G2
    split_ifs
    · exact le_rfl
    · have h1 : ((1 : ℝ) / 2) ^ (c - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : ((1 : ℝ) / 2) ^ (c' - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have := mul_le_one₀ h1 (by positivity) h2
      linarith
  · have key : ∀ r ∈ range R₀, er r * ∑ n ∈ range (2 ^ (R - 1 - r)), G2 c c' R₀ (2 ^ r * (2 * n + 1)) =
        2 ^ R * (er r * (1 / 2) ^ (r + 1) *
          (if r % 2 = 0 then (1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1) else
            (1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1))) := by
      intro r hr
      have hr := mem_range.1 hr
      have e : ∀ n, G2 c c' R₀ (2 ^ r * (2 * n + 1)) = (1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1) :=
        fun n => by
          have : 0 < 2 ^ r * (2 * n + 1) := by positivity
          unfold G2; rw [vr_mul]; exact if_neg (by omega)
      simp only [e]
      rw [sum_const, card_range, nsmul_eq_mul, ite_self]
      push_cast
      rw [half_pow_sub (by omega)]; ring
    rw [sum_congr rfl key, ← mul_sum]
    have h3 := sum_er hl hl R₀
    have h4 : (0 : ℝ) < 2 ^ R := by positivity
    linarith [mul_le_mul_of_nonneg_left h3 h4.le]

/-- The number of pairs with a width `≤ j`, with the weights `Fr`. -/
theorem pair_sum (h : ¬(c ≤ 1 ∧ c' ≤ 1)) (z : ℕ) {R₀ R : ℕ} (hR0 : R₀ < R)
    (h1 : R₀ + (c - 1) ≤ R) (h2 : R₀ + (c' - 1) ≤ R) {m₀ : ℝ}
    (hm : m₀ = 3 / 4 * ((1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1)) + 2 * (1 / 2) ^ R₀) {M : ℕ}
    (hM : M = 2 ^ R * ∏ q ∈ Qs z, q) (j : ℕ) :
    ∑ q ∈ (I2 K c c').filter (fun q => (wd c c' q.1 q.2).toNat ≤ j), Fr τ c c' R₀ R q.1 q.2 ≤
      m₀ * PQ (Qs z) * (omega (sn c) (sn c') / 2) * (j : ℝ) ^ 2 +
        m₀ * (M * (3 + M) + (1 + M)) * j := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = max (sn c) (sn c') := ⟨_, rfl⟩
  have s2 : 2 ≤ s₀ := hs₀ ▸ two_le_max h
  have s2' : (2 : ℝ) ≤ s₀ := by exact_mod_cast s2
  have sm : (s₀ : ℝ) = max (sn c : ℝ) (sn c') := by rw [hs₀]; push_cast; rfl
  have hMpos : 0 < M := hM ▸ Nat.mul_pos (by positivity) (prod_pos fun q hq => (Qs_prime hq).pos)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hm0 : 0 ≤ m₀ := by rw [hm]; positivity
  obtain ⟨hP0, hP1⟩ := PQ_bd z
  rw [sum_dir h, ← hs₀]
  obtain ⟨n, hn⟩ : ∃ n, n = j / s₀ := ⟨_, rfl⟩
  rw [← hn]
  have hnj : ∀ i ∈ range n, s₀ * (i + 1) ≤ j := fun i hi => by
    have := mem_range.1 hi
    exact (Nat.mul_le_mul_left _ (by omega : i + 1 ≤ n)).trans (hn ▸ Nat.mul_div_le j s₀)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : n = 0 := by rw [hn, Nat.zero_div]
    simp [this]
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨f, pf, f0, fa, fav⟩ := res_fun (G := G2 c c' R₀) (G2_nonneg c c' R₀) (show 1 ≤ R by omega)
  obtain ⟨per, hav⟩ := pf.sieve (by positivity) (fun q => 1 / (q : ℝ)) (Qs z)
    (fun q hq => Qs_prime hq) fun q hq => Qs_coprime hq R
  rw [← hM] at per hav
  have hav' : av (2 ^ R) f ≤ m₀ := by
    rw [fav, div_le_iff₀ (by positivity), hm]; exact mean_G2 c c' hR0.le
  have W0 : ∀ x, 0 ≤ f x * sv (Qs z) (fun q => 1 / (q : ℝ)) x := fun x =>
    mul_nonneg (f0 x) (sv_nonneg (fun q hq => div_le_one_of_le₀
      (by exact_mod_cast (Qs_prime hq).one_lt.le) (by positivity)) x)
  have sle : (sn c : ℝ) ≤ s₀ ∧ (sn c' : ℝ) ≤ s₀ := by
    rw [sm]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  have key := lin_sum per hMpos W0 (c₁ := 2) (c₂ := sn c + sn c') (c₃ := 1 + M) (s := s₀) (j := j)
    (n := n) (by norm_num) (by positivity) (by positivity) (by linarith) (by linarith) (by linarith)
    (by rw [hn]; exact_mod_cast Nat.div_mul_le_self j s₀)
  have term : ∀ i ∈ range n, ∑ a' ∈ Ta K c c' j (i + 1), Fr τ c c' R₀ R (i + 1) a' ≤
      f (i + 1) * sv (Qs z) (fun q => 1 / (q : ℝ)) (i + 1) *
        (2 * j - (sn c + sn c') * (i + 1) + (1 + M)) := by
    intro i hi
    have b1 := hnj i hi
    have b2 : (s₀ : ℝ) * (i + 1) ≤ j := by exact_mod_cast b1
    have b3 : (sn c : ℝ) * (i + 1) ≤ s₀ * (i + 1) :=
      mul_le_mul_of_nonneg_right sle.1 (by positivity)
    have b4 : (sn c' : ℝ) * (i + 1) ≤ s₀ * (i + 1) :=
      mul_le_mul_of_nonneg_right sle.2 (by positivity)
    have := fiber_sum τ c c' z hR0 h1 h2 (a := i + 1) (by omega)
      (T := Ta K c c' j (i + 1)) (u := (sn c : ℤ) * (i + 1 : ℕ) - j) (v := j - sn c' * (i + 1 : ℕ) + 1)
      (n := 2 * j - (sn c + sn c') * (i + 1) + 1)
      (fun a' ha' => (mem_Ta h ha').2) (by push_cast; linarith) (by linarith)
      fun a' ha' => (mem_Ta h ha').1
    refine this.trans (le_of_eq ?_)
    have h4 := fa (i + 1)
    push_cast at h4 ⊢
    rw [h4, hM]; push_cast; ring
  refine (sum_le_sum term).trans (key.trans ?_)
  have hPQ : ∏ q ∈ Qs z, (1 - 1 / (q : ℝ) / q) = PQ (Qs z) := rfl
  rw [hav, hPQ, sm, omega_half _ _ (by rw [← sm]; linarith), ← sm]
  have w0 : 0 ≤ omega (sn c) (sn c') / 2 := by
    rw [← omega_half _ _ (by rw [← sm]; linarith), ← sm]
    have : ((sn c : ℝ) + sn c') / (2 * (s₀ : ℝ) ^ 2) ≤ 2 / s₀ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have b1 : av (2 ^ R) f * PQ (Qs z) ≤ m₀ * PQ (Qs z) := mul_le_mul_of_nonneg_right hav' hP0
  have b2 : av (2 ^ R) f * PQ (Qs z) ≤ m₀ := b1.trans (mul_le_of_le_one_right hm0 hP1)
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b1 w0) (by positivity)
  · have s3 : (j : ℝ) / s₀ ≤ j := div_le_self (by linarith) (by linarith)
    have s4 : (M : ℝ) * (2 * j + (1 + M)) + (1 + M) * (j / s₀) ≤ (M * (3 + M) + (1 + M)) * j := by
      nlinarith [mul_nonneg hM0.le hM0.le, mul_le_mul_of_nonneg_left s3 (show 0 ≤ 1 + (M : ℝ) by linarith),
        mul_nonneg (mul_nonneg hM0.le (show 0 ≤ 1 + (M : ℝ) by linarith)) (show 0 ≤ (j : ℝ) - 1 by linarith)]
    have s5 : 0 ≤ (M : ℝ) * (2 * j + (1 + M)) + (1 + M) * (j / s₀) := by positivity
    refine (mul_le_mul b2 s4 s5 hm0).trans (le_of_eq (by ring))

/-- Formula (18), the two-line holes with the codes `c`, `c'`. -/
theorem lim_two (h : ¬(c ≤ 1 ∧ c' ≤ 1)) : Lim (fun K τ => g2 K τ c c')
    (p * ((1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1) * omega (sn c) (sn c'))) := by
  refine Lim.mk' fun ε hε => ?_
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = omega (sn c) (sn c') / 2 := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; positivity
  have l1 : l ≤ 1 := by
    rw [hl]
    exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  have hmax : (2 : ℝ) ≤ max (sn c : ℝ) (sn c') := by exact_mod_cast two_le_max h
  have w0 : 0 ≤ w := by
    rw [hw, ← omega_half _ _ (by linarith), sub_nonneg, div_le_div_iff₀ (by positivity) (by linarith)]
    have a := le_max_left (sn c : ℝ) (sn c')
    have b := le_max_right (sn c : ℝ) (sn c')
    nlinarith
  have hε' : 0 < ε / (2 * (w + 1)) := by positivity
  obtain ⟨z, hz⟩ : ∃ z, PQ (Qs z) ≤ 8 / 3 * p + ε / (2 * (w + 1)) := by
    obtain ⟨z, hz⟩ := (tendsto_PQ.eventually
      (gt_mem_nhds (show 8 / 3 * p < 8 / 3 * p + ε / (2 * (w + 1)) by linarith))).exists
    exact ⟨z, hz.le⟩
  obtain ⟨hP0, hP1⟩ := PQ_bd z
  obtain ⟨R₀, hR₀⟩ := small_half (B := 2 * w) (show 0 < ε / 2 by linarith)
  obtain ⟨R, hR⟩ : ∃ R, R = R₀ + (c - 1) + (c' - 1) + 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ R * ∏ q ∈ Qs z, q := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = 3 / 4 * l + 2 * (1 / 2) ^ R₀ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m₀ := by rw [hm₀]; positivity
  obtain ⟨α, hα⟩ : ∃ α, α = m₀ * PQ (Qs z) * w := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = m₀ * (M * (3 + M) + (1 + M)) := ⟨_, rfl⟩
  have α0 : 0 ≤ α := by rw [hα]; positivity
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  refine ⟨α, 2 * α * 2 ^ R + 2 * β * (1 + 2 ^ R), ?_, fun K τ => ?_⟩
  · have e : omega (sn c) (sn c') = 2 * w := by rw [hw]; ring
    rw [hα, hm₀, e]
    have q1 : 3 / 4 * l * w * PQ (Qs z) ≤ 3 / 4 * l * w * (8 / 3 * p + ε / (2 * (w + 1))) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have q2 : 2 * (1 / 2) ^ R₀ * w * PQ (Qs z) ≤ 2 * (1 / 2) ^ R₀ * w :=
      mul_le_of_le_one_right (by positivity) hP1
    have q3 : l * w * (ε / (2 * (w + 1))) ≤ ε / 2 := by
      have : l * w ≤ w + 1 := by nlinarith
      refine (mul_le_mul_of_nonneg_right this hε'.le).trans (le_of_eq ?_)
      field_simp
    have q4 : 0 ≤ l * w * (ε / (2 * (w + 1))) := by positivity
    rw [← hl]
    linarith
  · have key := pairs_pos (I2 K c c') (fun q => (wd c c' q.1 q.2).toNat)
      (fun q => Fr τ c c' R₀ R q.1 q.2) (α := α) (β := β) (c := 2 ^ R) (K := K) α0 β0 (by positivity)
      (fun q hq => ⟨(I2_width h hq).2.2.2.1, (I2_width h hq).2.2.2.2.1⟩) fun j _ => by
        rw [hα, hβ, hw]
        exact pair_sum h z (by omega) (by omega) (by omega) (by rw [hm₀, hl]) hM j
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have t : g2 K τ c c' ≤ ∑ q ∈ I2 K c c', Fr τ c c' R₀ R q.1 q.2 *
        (((K : ℝ) - ((wd c c' q.1 q.2).toNat : ℝ) + 2 ^ R) / ((wd c c' q.1 q.2).toNat : ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨-, -, -, h4, h5, h6⟩ := I2_width h hq
      have := xc_le (K := K) (τ := τ) (c := c) (c' := c') (R₀ := R₀) (R := R) (a := q.1) (a' := q.2)
        (by omega) (by omega) (by omega) (by omega)
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have e : ((wd c c' q.1 q.2 : ℤ) : ℝ) = (((wd c c' q.1 q.2).toNat : ℕ) : ℝ) := by
        rw [← Int.cast_natCast, h6]
      rw [← e, mul_comm]; exact this
    refine t.trans (key.trans ?_)
    have s1 : (1 : ℝ) ≤ √((K : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
    have s2 : √(K : ℝ) ≤ √((K : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have s0 := Real.sqrt_nonneg (K : ℝ)
    have pR : (0 : ℝ) < 2 ^ R := by positivity
    have u1 : 2 * α * 2 ^ R * K ≤ 2 * α * 2 ^ R * (((K : ℝ) + 1) * √((K : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have u2 : ((K : ℝ) + 2 ^ R) * √(K : ℝ) ≤ (1 + 2 ^ R) * (((K : ℝ) + 1) * √((K : ℝ) + 1)) := by
      rw [← mul_assoc]
      refine mul_le_mul ?_ s2 s0 (by positivity)
      nlinarith
    have u3 := mul_le_mul_of_nonneg_left u2 (show 0 ≤ 2 * β by linarith)
    linarith

/-! ### A bound for all codes -/

theorem sn_pow {c : ℕ} (h : 1 ≤ c) : sn c = 2 ^ (c - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rfl

theorem max_sn (h : ¬(c ≤ 1 ∧ c' ≤ 1)) : max (sn c) (sn c') = 2 ^ max (c - 1) (c' - 1) := by
  have mono : ∀ {c d : ℕ}, c ≤ d → sn c ≤ sn d := fun {c d} h => by
    cases c with
    | zero => exact Nat.zero_le _
    | succ c =>
      rw [sn_pow (by omega), sn_pow (by omega)]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases le_total c c' with h' | h'
  · rw [max_eq_right (mono h'), max_eq_right (by omega), sn_pow (by omega)]
  · rw [max_eq_left (mono h'), max_eq_left (by omega), sn_pow (by omega)]

/-- At most the proportion `2^(-μ)` of the positions is possible. -/
theorem xc_le' (h : ¬(c ≤ 1 ∧ c' ≤ 1)) {q : ℕ × ℤ} (hq : q ∈ I2 K c c') :
    (xc K τ c c' q.1 q.2 : ℝ) ≤ K * (1 / 2) ^ max (c - 1) (c' - 1) := by
  obtain ⟨a, a'⟩ := q
  obtain ⟨h1, -, h3, -, h5, h6⟩ := I2_width h hq
  simp only at h1 h3 h5 h6 ⊢
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (c - 1) (c' - 1) := ⟨_, rfl⟩
  rw [max_sn h, ← hμ] at h3
  rw [← hμ]
  have len : (((K - max ((sn c : ℤ) * a) (a' + sn c' * a) : ℤ) : ℝ) - ((-min 0 a' : ℤ) : ℝ)) =
      (K : ℝ) - (((wd c c' a a').toNat : ℕ) : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ) (wd c c' a a').toNat, h6]; unfold wd; push_cast; ring
  have pw : ((2 ^ (vr a + μ) : ℕ) : ℝ) ≤ (((wd c c' a a').toNat : ℕ) : ℝ) := by
    have : 2 ^ (vr a + μ) ≤ (wd c c' a a').toNat := by
      refine le_trans ?_ h3
      rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (pow_vr_le h1)
    exact_mod_cast this
  have hK : (0 : ℝ) ≤ (K : ℝ) - (((wd c c' a a').toNat : ℕ) : ℝ) := by
    have : (((wd c c' a a').toNat : ℕ) : ℝ) < K := by exact_mod_cast h5
    linarith
  have main : ∀ {f : ℤ → ℝ}, Per (2 ^ (vr a + μ)) f → (∀ x, 0 ≤ f x) → av (2 ^ (vr a + μ)) f = (1 / 2) ^ μ →
      (∀ x, Q2 τ c c' (vr a) x (x + a') → 1 ≤ f x) → (xc K τ c c' a a' : ℝ) ≤ K * (1 / 2) ^ μ := by
    intro f pf f0 hav hf
    have := pf.sum_le' (T := Ico (-min 0 a') (K - max ((sn c : ℤ) * a) (a' + sn c' * a)))
      (by positivity) f0 subset_rfl (le_of_eq len) hK
    rw [hav] at this
    have h7 : (xc K τ c c' a a' : ℝ) ≤
        ∑ x ∈ Ico (-min 0 a') (K - max ((sn c : ℤ) * a) (a' + sn c' * a)), f x := by
      unfold xc
      rw [card_filter]; push_cast
      refine sum_le_sum fun x _ => ?_
      by_cases hx : Q2 τ c c' (vr a) x (x + a')
      · rw [if_pos hx]; exact hf x hx
      · rw [if_neg hx]; exact f0 x
    refine h7.trans (this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have hsg : ∀ s : ℤ, (s = 1 ∨ s = -1) → av (2 ^ (vr a + μ)) (sg τ (vr a) μ s) = (1 / 2) ^ μ := by
    intro s hs
    rw [av, sum_sg τ le_rfl hs]; push_cast; field_simp
  rcases le_total (c - 1) (c' - 1) with h' | h'
  · rw [max_eq_right h'] at hμ
    have pf := per_sg τ (le_refl (vr a + μ)) (-1)
    refine main (f := fun x => sg τ (vr a) μ (-1) (x + a')) (fun x => ?_) (fun x => ind_nonneg _ _) ?_ ?_
    · simp only; rw [add_right_comm, pf]
    · rw [← hsg (-1) (Or.inr rfl), ← pf.av_shift a']
      simp only [add_comm]
    · intro x hx
      exact le_of_eq (ind_pos (A := fun x => ∀ l ∈ Lv (vr a) μ, τ.s l x = -1)
        (mem_Lv.2 (hμ ▸ hx.2))).symm
  · rw [max_eq_left h'] at hμ
    refine main (per_sg τ (le_refl (vr a + μ)) 1) (fun x => ind_nonneg _ _) (hsg 1 (Or.inl rfl)) ?_
    intro x hx
    exact le_of_eq (ind_pos (A := fun x => ∀ l ∈ Lv (vr a) μ, τ.s l x = 1)
      (mem_Lv.2 (hμ ▸ hx.1))).symm

theorem count_pairs (h : ¬(c ≤ 1 ∧ c' ≤ 1)) (j : ℕ) :
    ((((I2 K c c').filter fun q => (wd c c' q.1 q.2).toNat ≤ j).card : ℕ) : ℝ) ≤
      2 / (max (sn c) (sn c') : ℕ) * (j : ℝ) ^ 2 := by
  have h1 := sum_dir (K := K) h (fun _ _ => 1) j
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = max (sn c) (sn c') := ⟨_, rfl⟩
  have s2 : 2 ≤ s₀ := hs₀ ▸ two_le_max h
  have s2' : (0 : ℝ) < s₀ := by exact_mod_cast (by omega : 0 < s₀)
  rw [← hs₀] at h1 ⊢
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have t : ∀ i ∈ range (j / s₀), (((Ta K c c' j (i + 1)).card : ℕ) : ℝ) ≤ 2 * j := by
    intro i hi
    have h2 := card_le_card fun a' ha' => (mem_Ta h (K := K) (j := j) (a := i + 1) ha').2
    rw [Int.card_Ico] at h2
    have h3 : s₀ * 1 ≤ s₀ * (i + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : s₀ * (i + 1) ≤ sn c * (i + 1) + sn c' * (i + 1) := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have h5 : (Ta K c c' j (i + 1)).card ≤ 2 * j := by
      refine h2.trans ?_
      push_cast
      have h4' : (s₀ : ℤ) * 1 ≤ sn c * ((i : ℤ) + 1) + sn c' * ((i : ℤ) + 1) := by exact_mod_cast h3.trans h4
      omega
    exact_mod_cast h5
  refine (sum_le_sum t).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h6 : ((j / s₀ : ℕ) : ℝ) ≤ j / s₀ := Nat.cast_div_le
  calc ((j / s₀ : ℕ) : ℝ) * (2 * j) ≤ j / s₀ * (2 * j) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

/-- A bound for all codes; the sum over all codes converges. -/
theorem g2_le (h : ¬(c ≤ 1 ∧ c' ≤ 1)) (K : ℕ) (τ : Signature) :
    g2 K τ c c' ≤ 4 * ((1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1)) * (K : ℝ) ^ 2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (c - 1) (c' - 1) := ⟨_, rfl⟩
  have hs : ((max (sn c) (sn c') : ℕ) : ℝ) = 2 ^ μ := by rw [max_sn h, hμ]; push_cast; rfl
  have h1 := pairs_inv (I2 K c c') (fun q => (wd c c' q.1 q.2).toNat) (K := K)
    (α := 2 / (max (sn c) (sn c') : ℕ)) (by positivity)
    (fun q hq => ⟨(I2_width h hq).2.2.2.1, (I2_width h hq).2.2.2.2.1⟩) fun j _ => count_pairs h j
  rw [hs] at h1
  have h2 : g2 K τ c c' ≤ ∑ q ∈ I2 K c c', K * (1 / 2) ^ μ * (1 / ((wd c c' q.1 q.2).toNat : ℝ)) := by
    refine sum_le_sum fun q hq => ?_
    have := xc_le' (τ := τ) h hq
    rw [← hμ] at this
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right this (by positivity)
  rw [← mul_sum] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
  have h3 : (1 / 2 : ℝ) ^ μ * (1 / 2) ^ μ ≤ (1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have e : (K : ℝ) * (1 / 2) ^ μ * (2 * (2 / 2 ^ μ) * K) =
      4 * ((1 / 2) ^ μ * (1 / 2) ^ μ) * (K : ℝ) ^ 2 := by
    have : (2 : ℝ) / 2 ^ μ = 2 * (1 / 2) ^ μ := by rw [div_eq_mul_one_div, one_div_pow]
    rw [this]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Lax219221Proofs
