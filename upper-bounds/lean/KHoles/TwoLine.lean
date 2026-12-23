import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The sums in Proposition 9 (holes on two lines)

`Sg r r'` is the sum `Σ_{r,r'}` of the paper. That these sums describe the numbers of two-line
holes is not proved here.
-/

namespace KHoles

/-- The function `ω`; see Section 5 of the paper. -/
noncomputable def omega (s s' : ℝ) : ℝ := (3 * max s s' - min s s') / max s s' ^ 2

theorem omega_comm (s s' : ℝ) : omega s s' = omega s' s := by
  rw [omega, omega, max_comm, min_comm]

theorem omega_two (s s' : ℝ) : omega (2 * s) (2 * s') = 1 / 2 * omega s s' := by
  rw [omega, omega, ← mul_max_of_nonneg _ _ (by norm_num), ← mul_min_of_nonneg _ _ (by norm_num)]
  by_cases h : max s s' = 0
  · simp [h]
  · field_simp

/-- The term of `Σ_{r,r'}`, `r, r' ≥ 2`, which belongs to the spans `2^e` and `2^e'`. -/
noncomputable def term (x : ℕ × ℕ) : ℝ :=
  (1 / 2) ^ x.1 * (1 / 2) ^ x.2 * omega (2 ^ x.1) (2 ^ x.2)

theorem term_succ (e e' : ℕ) : term (e + 1, e' + 1) = 1 / 8 * term (e, e') := by
  simp only [term, pow_succ' (2 : ℝ), omega_two, pow_succ (1 / 2 : ℝ)]; ring

theorem term_comm (e e' : ℕ) : term (e, e') = term (e', e) := by
  simp only [term]; rw [omega_comm]; ring

theorem term_zero (e : ℕ) : term (0, e) = 3 * (1 / 4) ^ e - (1 / 8) ^ e := by
  have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h2 : (1 / 4 : ℝ) ^ e = (1 / 2) ^ e * (1 / 2) ^ e := by rw [← mul_pow]; norm_num
  have h3 : (1 / 8 : ℝ) ^ e = (1 / 2) ^ e * (1 / 2) ^ e * (1 / 2) ^ e := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h4 : (1 / 2 : ℝ) ^ e = (2 ^ e)⁻¹ := by rw [one_div, inv_pow]
  simp only [term, pow_zero, omega, max_eq_right h1, min_eq_left h1, h2, h3, h4]
  generalize (2 : ℝ) ^ e = y at *
  field_simp

theorem omega_bd (e e' : ℕ) : 0 ≤ omega (2 ^ e) (2 ^ e') ∧ omega (2 ^ e) (2 ^ e') ≤ 3 := by
  have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ max (2 ^ e) (2 ^ e') := le_max_of_le_left h1
  have h3 : (0 : ℝ) < min (2 ^ e) (2 ^ e') := lt_min (by positivity) (by positivity)
  have h4 : min ((2 : ℝ) ^ e) (2 ^ e') ≤ max (2 ^ e) (2 ^ e') := min_le_max
  rw [omega]
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem summable_term : Summable term := by
  have h : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have := (h.mul_of_nonneg h (fun n => by positivity) (fun n => by positivity)).mul_left 3
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) this
  · exact mul_nonneg (by positivity) (omega_bd _ _).1
  · rw [term, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (omega_bd _ _).2 (by positivity)

theorem row : HasSum (fun e => term (0, e)) (20 / 7) := by
  have h1 := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 3
  have h2 := hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  convert h1.sub h2 using 1
  · funext e; exact term_zero e
  · norm_num

/-- `Σ_{1,2}`. -/
theorem sigma_12 : HasSum (fun e : ℕ => (1 / 2 : ℝ) ^ e * omega 0 (2 ^ e)) 4 := by
  convert (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 3 using 1
  · funext e
    have h1 : (0 : ℝ) ≤ 2 ^ e := by positivity
    have h2 : (1 / 4 : ℝ) ^ e = (1 / 2) ^ e * (1 / 2) ^ e := by rw [← mul_pow]; norm_num
    have h4 : (1 / 2 : ℝ) ^ e = (2 ^ e)⁻¹ := by rw [one_div, inv_pow]
    have h5 : (0 : ℝ) < 2 ^ e := by positivity
    simp only [omega, max_eq_right h1, min_eq_left h1, h2, h4]
    generalize (2 : ℝ) ^ e = y at *
    field_simp; ring
  · norm_num

/-- `Σ_{1,3}`. -/
theorem sigma_13 : HasSum (fun e : ℕ => (1 / 2 : ℝ) ^ (e + 1) * omega 0 (2 ^ (e + 1))) 1 := by
  have := (hasSum_nat_add_iff' 1).2 sigma_12
  convert this using 1
  norm_num [omega]

theorem tsum_split {f : ℕ × ℕ → ℝ} (h : Summable f) :
    ∑' x, f x = ∑' e, f (0, e) + ∑' x : ℕ × ℕ, f (x.1 + 1, x.2) := by
  have h1 : Summable fun x : ℕ × ℕ => f (x.1 + 1, x.2) :=
    h.comp_injective (i := fun x : ℕ × ℕ => (x.1 + 1, x.2)) fun a b h => by
      simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
  rw [h.tsum_prod, h1.tsum_prod, h.prod.tsum_eq_zero_add]

theorem tsum_split' {f : ℕ × ℕ → ℝ} (h : Summable f) :
    ∑' x, f x = ∑' e, f (e, 0) + ∑' x : ℕ × ℕ, f (x.1, x.2 + 1) := by
  have h1 : Summable (f ∘ Prod.swap) := (Equiv.prodComm ℕ ℕ).summable_iff.2 h
  have := tsum_split h1
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq f, ← (Equiv.prodComm ℕ ℕ).tsum_eq fun x : ℕ × ℕ => f (x.1, x.2 + 1)]
  exact this

theorem summable_shift : Summable fun x : ℕ × ℕ => term (x.1 + 1, x.2) :=
  summable_term.comp_injective (i := fun x : ℕ × ℕ => (x.1 + 1, x.2)) fun a b h => by
    simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2

theorem sigma : ∑' x, term x = 208 / 49 ∧ ∑' x : ℕ × ℕ, term (x.1 + 1, x.2) = 68 / 49 ∧
    ∑' x : ℕ × ℕ, term (x.1 + 1, x.2 + 1) = 26 / 49 := by
  have a := tsum_split summable_term
  have b := tsum_split' summable_shift
  have c : ∑' e, term (e + 1, 0) = 20 / 7 - 2 := by
    have := row.summable.tsum_eq_zero_add
    rw [row.tsum_eq, term_zero] at this
    have e : (fun e => term (e + 1, 0)) = fun e => term (0, e + 1) := by
      funext e; exact term_comm _ _
    rw [e]; norm_num at this; linarith
  have d : ∑' x : ℕ × ℕ, term (x.1 + 1, x.2 + 1) = 1 / 8 * ∑' x, term x := by
    rw [← tsum_mul_left]; congr 1; funext x; exact term_succ _ _
  rw [row.tsum_eq] at a
  simp only [c] at b
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- `Σ_{r,r'}`: `r` and `r'` are the numbers of vertices on the two lines. -/
noncomputable def Sg : ℕ → ℕ → ℝ
  | 1, 2 => ∑' e : ℕ, (1 / 2 : ℝ) ^ e * omega 0 (2 ^ e)
  | 1, 3 => ∑' e : ℕ, (1 / 2 : ℝ) ^ (e + 1) * omega 0 (2 ^ (e + 1))
  | 2, 2 => ∑' x, term x
  | 2, 3 => ∑' x : ℕ × ℕ, term (x.1 + 1, x.2)
  | 3, 3 => ∑' x : ℕ × ℕ, term (x.1 + 1, x.2 + 1)
  | _, _ => 0

/-- The limits of `κ_k(S)` in Proposition 9. -/
noncomputable def kappa : ℕ → ℝ
  | 3 => 2 * Sg 1 2 - 4
  | 4 => 2 * Sg 1 3 + Sg 2 2 - 1
  | 5 => 2 * Sg 2 3
  | 6 => Sg 3 3
  | _ => 0

theorem kappa_eq : kappa 3 = 4 ∧ kappa 4 = 257 / 49 ∧ kappa 5 = 136 / 49 ∧ kappa 6 = 26 / 49 := by
  obtain ⟨a, b, c⟩ := sigma
  simp only [kappa, Sg, sigma_12.tsum_eq, sigma_13.tsum_eq, a, b, c]
  norm_num

end KHoles
