import KHoles.Signature
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The functions `F_τ`, `F'_τ`, `H_τ` as real functions

"Above" was defined by the first non-zero coefficient of a power series in `δ`. Here it is
shown that this agrees with the position of the points `(i, f(i))` in the real plane, for every
`δ` with `0 < δ` and `δ (12 (j - i) + 2) ≤ 1`.
-/

namespace KHoles

/-- The function `F_τ`, `F'_τ` or `H_τ` with the parameter `δ`; see (7) in the paper. -/
noncomputable def fn (K : Kind) (τ : Signature) (δ : ℝ) (i : ℤ) : ℝ :=
  ∑' n, δ ^ n * (coeff τ K n i : ℝ)

/-- The point `(k, f k)` lies above the line through `(i, f i)` and `(j, f j)`, for `i < j`. -/
def RAbove (f : ℤ → ℝ) (i k j : ℤ) : Prop :=
  f i * ((j : ℝ) - k) + f j * ((k : ℝ) - i) < f k * ((j : ℝ) - i)

/-- The point `(k, f k)` lies below the line through `(i, f i)` and `(j, f j)`, for `i < j`. -/
def RBelow (f : ℤ → ℝ) (i k j : ℤ) : Prop :=
  f k * ((j : ℝ) - i) < f i * ((j : ℝ) - k) + f j * ((k : ℝ) - i)

theorem summable_bdd {d : ℕ → ℤ} {M δ : ℝ} (hM : ∀ n, |(d n : ℝ)| ≤ M) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 2) : Summable fun n => δ ^ n * (d n : ℝ) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h0 (by linarith : δ < 1)).mul_right M) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
  exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg h0 n)

theorem abs_sum_le {d : ℕ → ℤ} {M δ : ℝ} (hM : ∀ n, |(d n : ℝ)| ≤ M) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 2) : |∑' n, δ ^ n * (d n : ℝ)| ≤ 2 * M := by
  have hg := (hasSum_geometric_of_lt_one h0 (by linarith : δ < 1)).mul_right M
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h2 : (1 - δ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have := tsum_of_norm_bounded (f := fun n => δ ^ n * (d n : ℝ)) hg fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
    exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg h0 n)
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_right h2 hM0)

/-- The first non-zero coefficient decides the sign of a power series. -/
theorem LexPos.sum_pos {d : ℕ → ℤ} {M δ : ℝ} (h : LexPos d) (hM : ∀ n, |(d n : ℝ)| ≤ M)
    (h0 : 0 < δ) (h1 : δ * (2 * M + 2) ≤ 1) : 0 < ∑' n, δ ^ n * (d n : ℝ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h2 : δ ≤ 1 / 2 := by nlinarith [mul_nonneg h0.le hM0]
  obtain ⟨n, hn, hp⟩ := h
  induction n generalizing d with
  | zero =>
    have hs := (summable_bdd hM h0.le h2).tsum_eq_zero_add
    have e : ∑' n, δ ^ (n + 1) * (d (n + 1) : ℝ) = δ * ∑' n, δ ^ n * (d (n + 1) : ℝ) := by
      rw [← tsum_mul_left]; congr 1; funext n; ring
    have hb := abs_sum_le (d := fun n => d (n + 1)) (fun n => hM (n + 1)) h0.le h2
    rw [hs, e]
    have hd : (1 : ℝ) ≤ d 0 := by exact_mod_cast hp
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hb) h0.le
    simp only [pow_zero, one_mul]
    nlinarith
  | succ n ih =>
    have hs := (summable_bdd hM h0.le h2).tsum_eq_zero_add
    have e : ∑' n, δ ^ (n + 1) * (d (n + 1) : ℝ) = δ * ∑' n, δ ^ n * (d (n + 1) : ℝ) := by
      rw [← tsum_mul_left]; congr 1; funext n; ring
    rw [hs, e, hn 0 (by omega), Int.cast_zero, mul_zero, zero_add]
    exact mul_pos h0 (ih (d := fun n => d (n + 1)) (fun n => hM (n + 1))
      (fun m hm => hn (m + 1) (by omega)) hp)

variable (K : Kind) (τ : Signature)

theorem coeff_abs_le (n : ℕ) (i : ℤ) : |(coeff τ K n i : ℝ)| ≤ 3 := by
  have : |coeff τ K n i| ≤ 3 := by
    rw [abs_le]
    cases K with
    | F => have a := τ.sign (2 * n) i; have b := τ.sign (2 * n + 1) i; simp only [coeff]; omega
    | G =>
      cases n with
      | zero => have a := τ.sign 0 i; simp only [coeff]; omega
      | succ n =>
        have a := τ.sign (2 * n + 1) i; have b := τ.sign (2 * n + 2) i; simp only [coeff]; omega
    | H => have a := τ.sign n i; simp only [coeff]; omega
  exact_mod_cast this

variable {K τ}

theorem D_abs_le {i k j : ℤ} (h1 : i < k) (h2 : k < j) (n : ℕ) :
    |(D (coeff τ K n) i k j : ℝ)| ≤ 6 * ((j : ℝ) - i) := by
  have a := abs_le.1 (coeff_abs_le K τ n i)
  have b := abs_le.1 (coeff_abs_le K τ n k)
  have c := abs_le.1 (coeff_abs_le K τ n j)
  have h1' : (0 : ℝ) < k - i := by have : (i : ℝ) < k := by exact_mod_cast h1
                                   linarith
  have h2' : (0 : ℝ) < j - k := by have : (k : ℝ) < j := by exact_mod_cast h2
                                   linarith
  rw [D, abs_le]; push_cast
  constructor <;> nlinarith

theorem D_sum {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) (i k j : ℤ) :
    ∑' n, δ ^ n * (D (coeff τ K n) i k j : ℝ) = fn K τ δ k * ((j : ℝ) - i) -
      fn K τ δ i * ((j : ℝ) - k) - fn K τ δ j * ((k : ℝ) - i) := by
  have s : ∀ i, HasSum (fun n => δ ^ n * (coeff τ K n i : ℝ)) (fn K τ δ i) := fun i =>
    (summable_bdd (fun n => coeff_abs_le K τ n i) h0.le h1).hasSum
  refine HasSum.tsum_eq ?_
  convert (((s k).mul_right ((j : ℝ) - i)).sub ((s i).mul_right ((j : ℝ) - k))).sub
    ((s j).mul_right ((k : ℝ) - i)) using 1
  funext n; rw [D]; push_cast; ring

/-- "Above" for the real functions, for all sufficiently small `δ > 0`. -/
theorem rAbove_iff {δ : ℝ} {i k j : ℤ} (h1 : i < k) (h2 : k < j) (h0 : 0 < δ)
    (hδ : δ * (12 * ((j : ℝ) - i) + 2) ≤ 1) :
    (RAbove (fn K τ δ) i k j ↔ Above K τ i k j) ∧ (RBelow (fn K τ δ) i k j ↔ Below K τ i k j) := by
  have hij : (0 : ℝ) < j - i := by
    have : (i : ℝ) < j := by exact_mod_cast h1.trans h2
    linarith
  have hh : δ ≤ 1 / 2 := by nlinarith [mul_pos h0 hij]
  have hδ' : δ * (2 * (6 * ((j : ℝ) - i)) + 2) ≤ 1 := by linarith
  have e := D_sum (K := K) (τ := τ) h0 hh i k j
  have pa : Above K τ i k j → RAbove (fn K τ δ) i k j := fun h => by
    have := h.sum_pos (D_abs_le h1 h2) h0 hδ'
    rw [e] at this; unfold RAbove; linarith
  have pb : Below K τ i k j → RBelow (fn K τ δ) i k j := fun h => by
    have := h.sum_pos (M := 6 * ((j : ℝ) - i)) (fun n => by
      push_cast; rw [abs_neg]; exact D_abs_le h1 h2 n) h0 hδ'
    have e2 : ∑' n, δ ^ n * ((-D (coeff τ K n) i k j : ℤ) : ℝ) =
        -∑' n, δ ^ n * (D (coeff τ K n) i k j : ℝ) := by
      rw [← tsum_neg]; congr 1; funext n; push_cast; ring
    rw [e2, e] at this; unfold RBelow; linarith
  refine ⟨⟨fun h => ?_, pa⟩, ⟨fun h => ?_, pb⟩⟩
  · refine (above_or_below K τ h1 h2).resolve_right fun h' => ?_
    have := pb h'; unfold RAbove at h; unfold RBelow at this; linarith
  · refine (above_or_below K τ h1 h2).resolve_left fun h' => ?_
    have := pa h'; unfold RBelow at h; unfold RAbove at this; linarith

end KHoles
