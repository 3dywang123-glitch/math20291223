import Lax219221.Constants
import Lax219221.HoleNumbers
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.Abel
import Lax219221Proofs.Local
import Lax219221Proofs.Val
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Upper limits, uniformly in the signature

`Lim F c` says that `F K τ ≤ (c + o(1)) K²`, uniformly in the signature `τ`. The main result is
`lim_one`, about sums over the lattice lines with `t + 1` points.
-/

namespace Lax219221Proofs

open Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (p c)
open Lax219221.HoleNumbers (h)
open Finset Filter Topology

/-- `F K τ ≤ (c + o(1)) K²`, uniformly in `τ`. -/
def Lim (F : ℕ → Signature → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ τ, F K τ ≤ (c + ε) * (K : ℝ) ^ 2

theorem er_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    C * (((K : ℝ) + 1) * √((K : ℝ) + 1)) ≤ ε * (K : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * |C| / ε) ^ 2)
  refine ⟨N + 1, fun K hK => ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hKN : (N : ℝ) ≤ K := by exact_mod_cast (by omega : N ≤ K)
  have h1 : 4 * |C| / ε ≤ √(K : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_iff₀ hε] at h1
  have h2 : √((K : ℝ) + 1) ≤ 2 * √(K : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]; linarith
  have h3 : 0 ≤ √(K : ℝ) := Real.sqrt_nonneg _
  have h4 : √(K : ℝ) * √(K : ℝ) = K := Real.mul_self_sqrt (by linarith)
  have h5 : ((K : ℝ) + 1) * √((K : ℝ) + 1) ≤ (2 * K) * (2 * √(K : ℝ)) :=
    mul_le_mul (by linarith) h2 (Real.sqrt_nonneg _) (by linarith)
  have h6 : 0 ≤ ((K : ℝ) + 1) * √((K : ℝ) + 1) := by positivity
  calc C * (((K : ℝ) + 1) * √((K : ℝ) + 1)) ≤ |C| * (((K : ℝ) + 1) * √((K : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h6
    _ ≤ |C| * ((2 * K) * (2 * √(K : ℝ))) := mul_le_mul_of_nonneg_left h5 (abs_nonneg C)
    _ = (4 * |C|) * √(K : ℝ) * K := by ring
    _ ≤ (√(K : ℝ) * ε) * √(K : ℝ) * K := by gcongr
    _ = ε * (√(K : ℝ) * √(K : ℝ)) * K := by ring
    _ = ε * (K : ℝ) ^ 2 := by rw [h4]; ring

theorem Lim.mk' {F : ℕ → Signature → ℝ} {c : ℝ} (h : ∀ ε > 0, ∃ m C : ℝ, m ≤ c + ε ∧
    ∀ (K : ℕ) τ, F K τ ≤ m * (K : ℝ) ^ 2 + C * (((K : ℝ) + 1) * √((K : ℝ) + 1))) : Lim F c := by
  intro ε hε
  obtain ⟨m, C, hm, hF⟩ := h (ε / 2) (by linarith)
  obtain ⟨K₀, hK₀⟩ := er_small C (show 0 < ε / 2 by linarith)
  refine ⟨K₀, fun K hK τ => (hF K τ).trans ?_⟩
  have h1 := hK₀ K hK
  have h2 : m * (K : ℝ) ^ 2 ≤ (c + ε / 2) * (K : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hm (by positivity)
  linarith

theorem Lim.mono {F G : ℕ → Signature → ℝ} {c d : ℝ} (h : Lim G c) (hF : ∀ K τ, F K τ ≤ G K τ)
    (hc : c ≤ d) : Lim F d := by
  intro ε hε
  obtain ⟨K₀, h⟩ := h ε hε
  refine ⟨K₀, fun K hK τ => (hF K τ).trans ((h K hK τ).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem Lim.add {F G : ℕ → Signature → ℝ} {c d : ℝ} (h : Lim F c) (h' : Lim G d) :
    Lim (fun K τ => F K τ + G K τ) (c + d) := by
  intro ε hε
  obtain ⟨K₀, h⟩ := h (ε / 2) (by linarith)
  obtain ⟨K₁, h'⟩ := h' (ε / 2) (by linarith)
  refine ⟨max K₀ K₁, fun K hK τ => ?_⟩
  have a := h K (le_trans (le_max_left _ _) hK) τ
  have b := h' K (le_trans (le_max_right _ _) hK) τ
  linarith

theorem Lim.zero : Lim (fun _ _ => 0) 0 := fun ε hε => ⟨0, fun K _ _ => by positivity⟩

theorem Lim.const_mul {F : ℕ → Signature → ℝ} {c a : ℝ} (h : Lim F c) (ha : 0 ≤ a) :
    Lim (fun K τ => a * F K τ) (a * c) := by
  intro ε hε
  obtain ⟨K₀, h⟩ := h (ε / (a + 1)) (by positivity)
  refine ⟨K₀, fun K hK τ => (mul_le_mul_of_nonneg_left (h K hK τ) ha).trans ?_⟩
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : a * (ε / (a + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
  linarith

theorem Lim.sum {ι : Type*} (I : Finset ι) {F : ι → ℕ → Signature → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ I, Lim (F i) (c i)) : Lim (fun K τ => ∑ i ∈ I, F i K τ) (∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Lim.zero
  | insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Infinite sums with a summable majorant. -/
theorem Lim.tsum {ι : Type*} {F : ι → ℕ → Signature → ℝ} {b c : ι → ℝ} (J : ℕ → Finset ι)
    (h : ∀ i, Lim (F i) (c i)) (hb : Summable b) (hc : Summable c) (hc0 : ∀ i, 0 ≤ c i)
    (hF : ∀ i K τ, F i K τ ≤ b i * (K : ℝ) ^ 2) (hF0 : ∀ i K τ, 0 ≤ F i K τ) :
    Lim (fun K τ => ∑ i ∈ J K, F i K τ) (∑' i, c i) := by
  classical
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    have := (hF0 i 1 ⟨fun l i => (-1) ^ ((i / 2 ^ l).natAbs), fun l i => neg_one_pow_eq_or ℤ _,
      fun l i => by
        rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by positivity)]
        rcases Int.even_or_odd (i / 2 ^ l) with h | h
        · rw [(Int.natAbs_even.2 h).neg_one_pow, (Int.natAbs_odd.2 (h.add_one)).neg_one_pow]
        · rw [(Int.natAbs_odd.2 h).neg_one_pow, (Int.natAbs_even.2 (h.add_one)).neg_one_pow]; rfl⟩).trans
      (hF i 1 _)
    simpa using this
  intro ε hε
  obtain ⟨S, hS⟩ := (summable_iff_vanishing_norm.1 hb) (ε / 2) (by linarith)
  obtain ⟨K₀, hK₀⟩ := (Lim.sum S fun i _ => h i) (ε / 2) (by linarith)
  refine ⟨K₀, fun K hK τ => ?_⟩
  have h1 : ∑ i ∈ J K, F i K τ ≤ ∑ i ∈ S, F i K τ + ∑ i ∈ J K \ S, F i K τ := by
    rw [← sum_union disjoint_sdiff]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => hF0 _ _ _
    by_cases h : i ∈ S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.2 ⟨hi, h⟩)
  have h2 : ∑ i ∈ J K \ S, F i K τ ≤ ε / 2 * (K : ℝ) ^ 2 := by
    refine (sum_le_sum fun i _ => hF i K τ).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := hS (J K \ S) sdiff_disjoint
    rw [Real.norm_of_nonneg (sum_nonneg fun i _ => hb0 i)] at this
    exact this.le
  have h3 := hK₀ K hK τ
  have h4 : ∑ i ∈ S, c i ≤ ∑' i, c i := hc.sum_le_tsum S fun i _ => hc0 i
  have h5 : (∑ i ∈ S, c i + ε / 2) * (K : ℝ) ^ 2 ≤ (∑' i, c i + ε / 2) * (K : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-! ### The primes -/

/-- The odd primes below `z`. -/
noncomputable def Qs (z : ℕ) : Finset ℕ := (range z).filter fun q => q.Prime ∧ q ≠ 2

/-- The proportion which is left by the primes in `Q`. -/
noncomputable def PQ (Q : Finset ℕ) : ℝ := ∏ q ∈ Q, (1 - 1 / (q : ℝ) / q)

theorem Qs_prime {z q : ℕ} (h : q ∈ Qs z) : q.Prime := (mem_filter.1 h).2.1

theorem Qs_coprime {z q : ℕ} (h : q ∈ Qs z) (R : ℕ) : Nat.Coprime q (2 ^ R) :=
  Nat.Coprime.pow_right _ ((Nat.coprime_primes (Qs_prime h) Nat.prime_two).2 (mem_filter.1 h).2.2)

theorem factor_bd {q : ℕ} (h : q.Prime) : 0 ≤ 1 - 1 / (q : ℝ) / q ∧ 1 - 1 / (q : ℝ) / q ≤ 1 := by
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h.one_lt.le
  have h2 : 1 / (q : ℝ) / q ≤ 1 := by
    rw [div_div, div_le_one (by positivity)]; nlinarith
  exact ⟨by linarith, by linarith [show 0 ≤ 1 / (q : ℝ) / q by positivity]⟩

theorem PQ_bd (z : ℕ) : 0 ≤ PQ (Qs z) ∧ PQ (Qs z) ≤ 1 :=
  ⟨prod_nonneg fun _ h => (factor_bd (Qs_prime h)).1,
    prod_le_one (fun _ h => (factor_bd (Qs_prime h)).1) fun _ h => (factor_bd (Qs_prime h)).2⟩

/-- The product over all odd primes is `8 / π²`. -/
theorem tendsto_PQ : Tendsto (fun z => PQ (Qs z)) atTop (𝓝 (8 / 3 * p)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => ((n : ℝ) ^ 2)⁻¹
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun a b => by push_cast; rw [mul_pow, mul_inv] }
  have hf : ∀ n, f n = 1 / (n : ℝ) ^ 2 := fun n => by simp [f]
  have hs : Summable fun n => ‖f n‖ := by
    simp only [hf]
    have := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    simpa using this
  have h1 := EulerProduct.eulerProduct_completely_multiplicative hs
  simp only [hf, hasSum_zeta.tsum_eq] at h1
  have h2 := (h1.inv₀ (by positivity)).const_mul (4 / 3)
  have e : 4 / 3 * (Real.pi ^ 2 / 6)⁻¹ = 8 / 3 * p := by
    rw [p]; have := Real.pi_pos; field_simp; norm_num
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with z hz
  have e2 : Nat.primesBelow z = insert 2 (Qs z) := by
    ext q
    simp only [Nat.primesBelow, Qs, mem_filter, mem_insert, mem_range]
    constructor
    · rintro ⟨a, b⟩; by_cases h : q = 2
      · exact Or.inl h
      · exact Or.inr ⟨a, b, h⟩
    · rintro (rfl | ⟨a, b, -⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨a, b⟩
  have e3 : ∀ q : ℕ, 1 - 1 / (q : ℝ) ^ 2 = 1 - 1 / (q : ℝ) / q := fun q => by rw [div_div, sq]
  rw [e2, prod_insert (by simp [Qs]), prod_inv_distrib, mul_inv, inv_inv, inv_inv, ← mul_assoc, PQ]
  simp only [e3]
  norm_num

/-! ### Euler's function -/

/-- The contribution of the prime `2`. -/
noncomputable def e₂ (a : ℕ) : ℝ := if a % 2 = 1 then 1 else 1 / 2

theorem e₂_bd (a : ℕ) : 0 ≤ e₂ a ∧ e₂ a ≤ 1 := by unfold e₂; split_ifs <;> norm_num

theorem tot_le {a : ℕ} (ha : 0 < a) (z : ℕ) :
    (a.totient : ℝ) / a ≤ e₂ a * sv (Qs z) (fun q => 1 / q) a := by
  classical
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : (a.totient : ℝ) / a = ∏ q ∈ a.primeFactors, (1 - 1 / (q : ℝ)) := by
    have := Nat.totient_eq_mul_prod_factors a
    have h : (a.totient : ℝ) = a * ∏ q ∈ a.primeFactors, (1 - (q : ℝ)⁻¹) := by
      have := congrArg (fun x : ℚ => (x : ℝ)) this
      push_cast at this; exact this
    rw [h]; field_simp
  have bd : ∀ {q : ℕ}, q.Prime → 0 ≤ 1 - 1 / (q : ℝ) ∧ 1 - 1 / (q : ℝ) ≤ 1 := by
    intro q h
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast h.one_lt.le
    have h2 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    have h3 : (0 : ℝ) ≤ 1 / q := by positivity
    exact ⟨by linarith, by linarith⟩
  have h2 : e₂ a * sv (Qs z) (fun q => 1 / q) a =
      ∏ q ∈ (insert 2 (Qs z)).filter (· ∣ a), (1 - 1 / (q : ℝ)) := by
    rw [prod_filter, prod_insert (by simp [Qs]), sv]
    congr 1
    · unfold e₂
      by_cases h : a % 2 = 1
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h, if_pos (by omega)]; norm_num
    · refine prod_congr rfl fun q _ => ?_
      by_cases h : q ∣ a
      · rw [if_pos h, if_pos (by exact_mod_cast h)]
      · rw [if_neg h, if_neg (by exact_mod_cast h)]; ring
  rw [h1, h2]
  have sub : (insert 2 (Qs z)).filter (· ∣ a) ⊆ a.primeFactors := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    refine Nat.mem_primeFactors.2 ⟨?_, h2, ha.ne'⟩
    rcases mem_insert.1 h1 with rfl | h
    · exact Nat.prime_two
    · exact Qs_prime h
  rw [← prod_sdiff sub]
  refine mul_le_of_le_one_left (prod_nonneg fun q hq =>
    (bd (Nat.prime_of_mem_primeFactors (sub hq))).1) ?_
  refine prod_le_one (fun q hq => ?_) fun q hq => ?_
  · exact (bd (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hq).1)).1
  · exact (bd (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hq).1)).2

end Lax219221Proofs
