import Lax219221.HoleNumbers
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.Patterns

/-!
# The sums over the first coordinates for triangles, parallelograms and three-line holes
-/

namespace Lax219221Proofs

open Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.HoleNumbers (h)
open Finset

/-- The sum which gives `p K²`; see `lim_phi`. -/
noncomputable def PHI (K : ℕ) : ℝ :=
  ∑ i ∈ range K, ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) * ((K : ℝ) - ((i + 1 : ℕ) : ℝ))

/-- The sum over the coprime pairs `(a, d)` with `a < d`. -/
theorem sum_lt (g : ℕ → ℝ) (K : ℕ) :
    ∑ q ∈ (range K ×ˢ range K).filter (fun q => q.1 < q.2 ∧ q.1.Coprime q.2), g q.2 =
      ∑ i ∈ range K, if i + 1 < K then ((i + 1).totient : ℝ) * g (i + 1) else 0 := by
  have h1 : ∑ q ∈ (range K ×ˢ range K).filter (fun q => q.1 < q.2 ∧ q.1.Coprime q.2), g q.2 =
      ∑ d ∈ range K, (d.totient : ℝ) * g d := by
    rw [sum_filter, sum_product_right]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_filter]
    change ∑ a ∈ (range K).filter (fun a => a < d ∧ a.Coprime d), g d = _
    rw [sum_const, nsmul_eq_mul]
    congr 2
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    have := mem_range.1 hd
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h, h'⟩; exact ⟨h, h'.symm⟩
    · rintro ⟨h, h'⟩; exact ⟨by omega, h, h'.symm⟩
  rw [h1]
  cases K with
  | zero => simp
  | succ K =>
    rw [sum_range_succ', sum_range_succ]
    simp only [Nat.totient_zero, Nat.cast_zero, zero_mul, add_zero, lt_irrefl, if_false]
    refine sum_congr rfl fun i hi => ?_
    rw [if_pos (by have := mem_range.1 hi; omega)]

theorem sum_lt_le {g h : ℕ → ℝ} {K : ℕ} (hh : ∀ i < K, 0 ≤ h (i + 1))
    (hg : ∀ i, i + 1 < K → g (i + 1) = h (i + 1) / ((i + 1 : ℕ) : ℝ)) :
    ∑ q ∈ (range K ×ˢ range K).filter (fun q => q.1 < q.2 ∧ q.1.Coprime q.2), g q.2 ≤
      ∑ i ∈ range K, ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) * h (i + 1) := by
  rw [sum_lt]
  refine sum_le_sum fun i hi => ?_
  have h0 := hh i (mem_range.1 hi)
  split_ifs with h'
  · rw [hg i h']; exact le_of_eq (by ring)
  · positivity

theorem sum_gt (g : ℕ → ℝ) (K : ℕ) :
    ∑ q ∈ (range K ×ˢ range K).filter (fun q => q.2 < q.1 ∧ q.1.Coprime q.2), g q.1 =
      ∑ q ∈ (range K ×ˢ range K).filter (fun q => q.1 < q.2 ∧ q.1.Coprime q.2), g q.2 := by
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
    exact mem_filter.2 ⟨mem_product.2 (mem_product.1 h1).symm, h2, h3.symm⟩
  · intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
    exact mem_filter.2 ⟨mem_product.2 (mem_product.1 h1).symm, h2, h3.symm⟩

/-- The pairs are sorted by the order of the two numbers. -/
theorem sum_cop {f : ℕ × ℕ → ℝ} {g h : ℕ → ℝ} {c : ℝ} {K : ℕ} (hc : 0 ≤ c)
    (h1 : ∀ q ∈ Cop K, q.1 < q.2 → f q ≤ g q.2) (h2 : ∀ q ∈ Cop K, q.2 < q.1 → f q ≤ h q.1)
    (h3 : (1, 1) ∈ Cop K → f (1, 1) ≤ c) :
    ∑ q ∈ Cop K, f q ≤
      ∑ q ∈ (range K ×ˢ range K).filter (fun q => q.1 < q.2 ∧ q.1.Coprime q.2), g q.2 +
      ∑ q ∈ (range K ×ˢ range K).filter (fun q => q.1 < q.2 ∧ q.1.Coprime q.2), h q.2 + c := by
  classical
  rw [← sum_gt h]
  have e : ∀ q ∈ Cop K, f q ≤ (if q.1 < q.2 then g q.2 else 0) + (if q.2 < q.1 then h q.1 else 0) +
      (if q = (1, 1) then c else 0) := by
    intro q hq
    have hq2 := (mem_filter.1 hq).2
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · have : q ≠ (1, 1) := by rintro rfl; simp at h
      rw [if_pos h, if_neg (by omega), if_neg this]
      linarith [h1 q hq h]
    · have h0 : q = (1, 1) := by
        rw [← h, Nat.coprime_self] at hq2
        exact Prod.ext hq2 (h ▸ hq2)
      subst h0
      rw [if_neg (by simp), if_neg (by simp), if_pos rfl]
      linarith [h3 hq]
    · have : q ≠ (1, 1) := by rintro rfl; simp at h
      rw [if_neg (by omega), if_pos h, if_neg this]
      linarith [h2 q hq h]
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
  refine add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) ?_
  · refine sum_congr ?_ fun _ _ => rfl
    ext q; simp only [Cop, mem_filter]; tauto
  · refine sum_congr ?_ fun _ _ => rfl
    ext q; simp only [Cop, mem_filter]; tauto
  · rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact hc

theorem cast_div_self (n m : ℕ) : ((n : ℕ) : ℝ) / m ≤ n := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · exact div_le_self (by positivity) (by exact_mod_cast h)

theorem tri_sum (K : ℕ) : ∑ q ∈ Cop K, ((K - max q.1 q.2 : ℕ) : ℝ) / (max q.1 q.2 : ℕ) ≤
    2 * PHI K + K := by
  have key := sum_cop (K := K) (f := fun q => ((K - max q.1 q.2 : ℕ) : ℝ) / (max q.1 q.2 : ℕ))
    (g := fun d => ((K - d : ℕ) : ℝ) / d) (h := fun d => ((K - d : ℕ) : ℝ) / d) (c := K)
    (by positivity) (fun q _ h => by simp only [max_eq_right h.le]; exact le_rfl)
    (fun q _ h => by simp only [max_eq_left h.le]; exact le_rfl)
    (fun _ => (cast_div_self _ _).trans (by exact_mod_cast Nat.sub_le _ _))
  have h2 := sum_lt_le (K := K) (g := fun d => ((K - d : ℕ) : ℝ) / d) (h := fun d => (K : ℝ) - d)
    (fun i hi => by simp only [sub_nonneg]; exact_mod_cast hi)
    fun i hi => by rw [Nat.cast_sub hi.le]
  refine key.trans ?_
  unfold PHI
  linarith

theorem par_sum (K : ℕ) : ∑ q ∈ Cop K, ((K - (q.1 + q.2) : ℕ) : ℝ) / (q.1 + q.2 : ℕ) ≤
    PHI K + K := by
  classical
  have h2 := sum_lt_le (K := K) (g := fun d => ((K - d : ℕ) : ℝ) / d) (h := fun d => (K : ℝ) - d)
    (fun i hi => by simp only [sub_nonneg]; exact_mod_cast hi)
    fun i hi => by rw [Nat.cast_sub hi.le]
  refine le_trans ?_ (add_le_add_left h2 _)
  rw [← sum_filter_add_sum_filter_not (Cop K) fun q => q.2 ≠ 0 ∧ q.1 + q.2 < K]
  refine add_le_add ?_ ?_
  · -- `(a, a') ↦ (a, a + a')`
    have inj : Set.InjOn (fun q : ℕ × ℕ => (q.1, q.1 + q.2))
        ((Cop K).filter fun q => q.2 ≠ 0 ∧ q.1 + q.2 < K : Finset (ℕ × ℕ)) := by
      intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    rw [← sum_image (f := fun r : ℕ × ℕ => ((K - r.2 : ℕ) : ℝ) / r.2) inj]
    refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => by positivity
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    obtain ⟨h1, h3, h4⟩ := mem_filter.1 hq
    obtain ⟨h5, h6⟩ := mem_filter.1 h1
    refine mem_filter.2 ⟨mem_product.2 ⟨(mem_product.1 h5).1, mem_range.2 h4⟩, ?_, ?_⟩
    · simp only; omega
    · simp only; rw [add_comm, Nat.coprime_add_self_right]; exact h6
  · -- only the pair `(1, 0)` remains
    have e : ∀ q ∈ (Cop K).filter fun q => ¬(q.2 ≠ 0 ∧ q.1 + q.2 < K),
        ((K - (q.1 + q.2) : ℕ) : ℝ) / (q.1 + q.2 : ℕ) ≤ if q = (1, 0) then (K : ℝ) else 0 := by
      intro q hq
      obtain ⟨h1, h3⟩ := mem_filter.1 hq
      obtain ⟨h5, h6⟩ := mem_filter.1 h1
      split_ifs with h
      · exact (cast_div_self _ _).trans (by exact_mod_cast Nat.sub_le _ _)
      · have h7 : K ≤ q.1 + q.2 := by
          by_contra h8
          apply h
          have h9 : q.2 = 0 := by by_contra h9; exact h3 ⟨h9, by omega⟩
          rw [h9, Nat.coprime_zero_right] at h6
          exact Prod.ext h6 h9
        rw [Nat.sub_eq_zero_of_le h7]; simp
    refine (sum_le_sum e).trans ?_
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity

/-- The sum which gives `(p / 24) K²`; see `lim_three`. -/
noncomputable def THR (s s' : ℤ) (K : ℕ) (τ : Signature) : ℝ :=
  ∑ i ∈ range (K / 2), ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) * N3 s s' K τ (i + 1)

theorem THR_eq (s s' : ℤ) (K : ℕ) (τ : Signature) :
    ∑ i ∈ range K, ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) * N3 s s' K τ (i + 1) =
      THR s s' K τ := by
  unfold THR
  symm
  refine sum_subset (range_subset_range.2 (Nat.div_le_self _ _)) fun i _ hi => ?_
  have h1 : K - 2 * (i + 1) = 0 := by rw [mem_range] at hi; omega
  unfold N3
  rw [h1]; simp

theorem three_sum (K : ℕ) (τ : Signature) :
    ∑ q ∈ Cop K, ((X3 K τ q).card : ℝ) / (2 * max q.1 q.2 : ℕ) ≤
      1 / 2 * THR 1 (-1) K τ + 1 / 2 * THR (-1) 1 K τ + 2 * K := by
  classical
  have small : ∀ q, ((X3 K τ q).card : ℝ) / (2 * max q.1 q.2 : ℕ) ≤ K := fun q => by
    refine (cast_div_self _ _).trans ?_
    have := (card_filter_le (range (K - 2 * max q.1 q.2)) fun x => 0 < q.1 → 0 < q.2 → Q3 τ x q.1 q.2)
    rw [card_range] at this
    exact_mod_cast this.trans (Nat.sub_le _ _)
  have key := sum_cop (K := K)
    (f := fun q => ((X3 K τ q).card : ℝ) / (2 * max q.1 q.2 : ℕ) -
      if q = (0, 1) ∨ q = (1, 0) then (K : ℝ) else 0)
    (g := fun d => N3 1 (-1) K τ d / 2 / d) (h := fun d => N3 (-1) 1 K τ d / 2 / d) (c := 0)
    le_rfl ?_ ?_ ?_
  · have h1 := sum_lt_le (K := K) (g := fun d => N3 1 (-1) K τ d / 2 / d)
      (h := fun d => N3 1 (-1) K τ d / 2) (fun i _ => by have := N3_nonneg 1 (-1) K τ (i + 1); positivity)
      fun i _ => rfl
    have h2 := sum_lt_le (K := K) (g := fun d => N3 (-1) 1 K τ d / 2 / d)
      (h := fun d => N3 (-1) 1 K τ d / 2) (fun i _ => by have := N3_nonneg (-1) 1 K τ (i + 1); positivity)
      fun i _ => rfl
    have e : ∀ s s', ∑ i ∈ range K, ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) *
        (N3 s s' K τ (i + 1) / 2) = 1 / 2 * THR s s' K τ := fun s s' => by
      rw [← THR_eq, mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [e] at h1 h2
    rw [sum_sub_distrib] at key
    have h3 : ∑ q ∈ Cop K, (if q = (0, 1) ∨ q = (1, 0) then (K : ℝ) else 0) ≤ 2 * K := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (Cop K).filter (fun q => q = (0, 1) ∨ q = (1, 0)) ⊆ {(0, 1), (1, 0)} := fun q hq => by
        have := (mem_filter.1 hq).2; simpa using this
      exact_mod_cast (card_le_card this).trans card_le_two
    linarith
  · intro q hq h
    have hq2 := (mem_filter.1 hq).2
    have n0 := N3_nonneg 1 (-1) K τ q.2
    split_ifs with h0
    · have := small q
      have : 0 ≤ N3 1 (-1) K τ q.2 / 2 / (q.2 : ℝ) := by positivity
      linarith
    · have h1 : 0 < q.1 := by
        rcases Nat.eq_zero_or_pos q.1 with h1 | h1
        · rw [h1, Nat.coprime_zero_left] at hq2
          exact absurd (Or.inl (Prod.ext h1 hq2)) h0
        · exact h1
      rw [sub_zero, max_eq_right h.le]
      push_cast
      rw [div_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      by_cases h3 : q.2 % 2 = 0
      · unfold N3; rw [if_pos h3]
        have : X3 K τ q ⊆ (range (K - 2 * q.2)).filter fun x : ℕ => τ.s 0 x = 1 ∧ τ.s (vr q.2) x = -1 := by
          intro x hx
          obtain ⟨h4, h5⟩ := mem_filter.1 hx
          rw [max_eq_right h.le] at h4
          refine mem_filter.2 ⟨h4, ?_⟩
          rcases h5 h1 (by omega) with ⟨-, -, -, a, b⟩ | ⟨a, -⟩
          · exact ⟨a, by simpa using b⟩
          · exact absurd a (by omega)
        exact_mod_cast card_le_card this
      · have : X3 K τ q = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => ?_
          rcases (mem_filter.1 hx).2 h1 (by omega) with ⟨-, -, a, -⟩ | ⟨a, -⟩ <;> omega
        rw [this]; simpa using n0
  · intro q hq h
    have hq2 := (mem_filter.1 hq).2
    have n0 := N3_nonneg (-1) 1 K τ q.1
    split_ifs with h0
    · have := small q
      have : 0 ≤ N3 (-1) 1 K τ q.1 / 2 / (q.1 : ℝ) := by positivity
      linarith
    · have h1 : 0 < q.2 := by
        rcases Nat.eq_zero_or_pos q.2 with h1 | h1
        · rw [h1, Nat.coprime_zero_right] at hq2
          exact absurd (Or.inr (Prod.ext hq2 h1)) h0
        · exact h1
      rw [sub_zero, max_eq_left h.le]
      push_cast
      rw [div_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      by_cases h3 : q.1 % 2 = 0
      · unfold N3; rw [if_pos h3]
        have : X3 K τ q ⊆ (range (K - 2 * q.1)).filter fun x : ℕ => τ.s 0 x = -1 ∧ τ.s (vr q.1) x = 1 := by
          intro x hx
          obtain ⟨h4, h5⟩ := mem_filter.1 hx
          rw [max_eq_left h.le] at h4
          refine mem_filter.2 ⟨h4, ?_⟩
          rcases h5 (by omega) h1 with ⟨a, -⟩ | ⟨-, -, -, a, b⟩
          · exact absurd a (by omega)
          · exact ⟨a, by simpa using b⟩
        exact_mod_cast card_le_card this
      · have : X3 K τ q = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => ?_
          rcases (mem_filter.1 hx).2 (by omega) h1 with ⟨a, -⟩ | ⟨-, -, a, -⟩ <;> omega
        rw [this]; simpa using n0
  · intro _
    have : X3 K τ (1, 1) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rcases (mem_filter.1 hx).2 (by norm_num) (by norm_num) with ⟨a, -⟩ | ⟨a, -⟩ <;> simp at a
    simp [this]

end Lax219221Proofs
