import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Averages of periodic functions

`av M f` is the average of `f` over `0, …, M - 1`. The averages are used for functions with the
period `M`, and `sum_le` bounds the sum of such a function over an interval.
-/

namespace KHoles

open Finset

/-- The average over one period. -/
noncomputable def av (M : ℕ) (f : ℤ → ℝ) : ℝ := (∑ j ∈ range M, f j) / M

/-- `f` has the period `M`. -/
def Per (M : ℕ) (f : ℤ → ℝ) : Prop := ∀ x, f (x + M) = f x

variable {M : ℕ} {f g : ℤ → ℝ}

theorem Per.mul (hf : Per M f) (hg : Per M g) : Per M fun x => f x * g x := fun x => by
  simp only [hf x, hg x]

theorem Per.nat_mul (hf : Per M f) (k : ℕ) : Per (M * k) f := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have : x + ((M * (k + 1) : ℕ) : ℤ) = x + ((M * k : ℕ) : ℤ) + M := by push_cast; ring
    rw [this, hf, ih]

theorem Per.int_mul (hf : Per M f) (x k : ℤ) : f (x + M * k) = f x := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have := hf.nat_mul n x; push_cast at this; exact this
  · have := hf.nat_mul n (x + M * -(n : ℤ)); push_cast at this
    rw [← this]; congr 1; ring

theorem Per.congr (hf : Per M f) {x y : ℤ} (h : x % M = y % M) : f x = f y := by
  have h1 := Int.emod_add_mul_ediv x M
  have h2 := Int.emod_add_mul_ediv y M
  rw [← h1, ← h2, hf.int_mul, hf.int_mul, h]

theorem sum_range_mul' {A : Type*} [AddCommMonoid A] (F : ℕ → A) (m n : ℕ) :
    ∑ i ∈ range (m * n), F i = ∑ j ∈ range n, ∑ k ∈ range m, F (m * j + k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- The sum over `M` consecutive numbers. -/
theorem Per.sum_shift (hf : Per M f) (c : ℤ) :
    ∑ j ∈ range M, f (c + j) = ∑ j ∈ range M, f j := by
  have step : ∀ c : ℤ, ∑ j ∈ range M, f (c + 1 + j) = ∑ j ∈ range M, f (c + j) := by
    intro c
    have h1 := sum_range_succ (fun j : ℕ => f (c + j)) M
    have h2 := sum_range_succ' (fun j : ℕ => f (c + j)) M
    have h3 : ∀ j : ℕ, f (c + ((j + 1 : ℕ) : ℤ)) = f (c + 1 + j) := fun j => by
      congr 1; push_cast; ring
    simp only [h3] at h2
    rw [h1, hf c] at h2
    simp only [Nat.cast_zero, add_zero] at h2
    linarith
  induction c using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih]
  | pred n ih => rw [← ih, ← step]; simp

theorem Per.av_shift (hf : Per M f) (c : ℤ) : av M (fun x => f (c + x)) = av M f := by
  rw [av, av, hf.sum_shift]

theorem av_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ av M f :=
  div_nonneg (sum_nonneg fun _ _ => h _) (Nat.cast_nonneg _)

theorem Per.sum_mul (hf : Per M f) (c : ℤ) (q : ℕ) :
    ∑ j ∈ range (M * q), f (c + j) = q * ∑ j ∈ range M, f j := by
  rw [sum_range_mul' (fun j : ℕ => f (c + j)) M q]
  have : ∀ i : ℕ, ∑ k ∈ range M, f (c + ((M * i + k : ℕ) : ℤ)) = ∑ j ∈ range M, f j := fun i => by
    rw [← hf.sum_shift (c + M * i)]
    exact sum_congr rfl fun k _ => by congr 1; push_cast; ring
  simp only [this, sum_const, card_range, nsmul_eq_mul]

theorem Per.av_mul (hf : Per M f) {q : ℕ} (hq : 0 < q) : av (M * q) f = av M f := by
  have := hf.sum_mul 0 q
  simp only [zero_add] at this
  rw [av, av, this]
  have : (0 : ℝ) < q := by exact_mod_cast hq
  push_cast; field_simp

/-- The sum over an interval. -/
theorem Per.sum_le (hf : Per M f) (hM : 0 < M) (h0 : ∀ x, 0 ≤ f x) (c : ℤ) (n : ℕ) :
    ∑ j ∈ range n, f (c + j) ≤ (n + M) * av M f := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : n ≤ M * (n / M + 1) := by
    have := Nat.lt_mul_div_succ n hM; omega
  have h2 : M * (n / M + 1) ≤ n + M := by
    have := Nat.mul_div_le n M; rw [Nat.mul_succ]; omega
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h1) fun _ _ _ => h0 _).trans ?_
  rw [hf.sum_mul]
  have h3 : ∑ j ∈ range M, f j = M * av M f := by rw [av]; field_simp
  rw [h3, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (av_nonneg h0)
  have : ((M * (n / M + 1) : ℕ) : ℝ) ≤ ((n + M : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at this ⊢; linarith

theorem sum_Ico_int (F : ℤ → ℝ) (c d : ℤ) :
    ∑ i ∈ Ico c d, F i = ∑ j ∈ range (d - c).toNat, F (c + j) := by
  refine sum_bij' (fun i _ => (i - c).toNat) (fun j _ => c + j) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
  · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
  · intro i hi; rw [mem_Ico] at hi; omega
  · intro j hj; omega
  · intro i hi; rw [mem_Ico] at hi; congr 1; omega

/-- The sum over a set of integers which is contained in an interval with at most `n` elements. -/
theorem Per.sum_le' (hf : Per M f) (hM : 0 < M) (h0 : ∀ x, 0 ≤ f x) {T : Finset ℤ} {c d : ℤ} {n : ℝ}
    (hT : T ⊆ Ico c d) (hn : (d : ℝ) - c ≤ n) (hn0 : 0 ≤ n) : ∑ i ∈ T, f i ≤ (n + M) * av M f := by
  refine (sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => h0 _).trans ?_
  rw [sum_Ico_int]
  refine (hf.sum_le hM h0 _ _).trans (mul_le_mul_of_nonneg_right ?_ (av_nonneg h0))
  have : (((d - c).toNat : ℕ) : ℝ) ≤ n := by
    rcases le_total 0 (d - c) with h | h
    · have e : (((d - c).toNat : ℕ) : ℤ) = d - c := Int.toNat_of_nonneg h
      have e' : (((d - c).toNat : ℕ) : ℝ) = (d : ℝ) - c := by
        rw [← Int.cast_natCast, e]; push_cast; ring
      rw [e']; exact hn
    · rw [Int.toNat_of_nonpos h]; simpa using hn0
  linarith

/-- Multiplication by a number which is prime to `M` permutes the residues. -/
theorem Per.sum_mul_left (hf : Per M f) {u : ℕ} (hu : Nat.Coprime u M) :
    ∑ j ∈ range M, f (u * j) = ∑ j ∈ range M, f j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have inj : Set.InjOn (fun j => u * j % M) (range M : Set ℕ) := by
    intro a ha b hb h
    have h1 : u * a ≡ u * b [MOD M] := h
    have h2 := Nat.ModEq.cancel_left_of_coprime (by rwa [Nat.gcd_comm]) h1
    exact h2.eq_of_lt_of_lt (mem_range.1 (mem_coe.1 ha)) (mem_range.1 (mem_coe.1 hb))
  have maps : ∀ j ∈ range M, u * j % M ∈ range M := fun j _ => mem_range.2 (Nat.mod_lt _ hM)
  refine sum_nbij (fun j => u * j % M) maps inj ?_ fun j _ => ?_
  · exact surjOn_of_injOn_of_card_le _ maps inj le_rfl
  · refine hf.congr ?_
    push_cast; rw [Int.emod_emod_of_dvd _ (dvd_refl _)]

theorem Per.av_mul_left (hf : Per M f) {u : ℕ} (hu : Nat.Coprime u M) :
    av M (fun x => f (u * x)) = av M f := by rw [av, av, hf.sum_mul_left hu]

/-- One step of the sieve. -/
theorem Per.sieve_step (hf : Per M f) (hM : 0 < M) {p : ℕ} (hp : 0 < p) (hpM : Nat.Coprime p M)
    (c : ℝ) : av (M * p) (fun i => f i * (1 - if (p : ℤ) ∣ i then c else 0)) =
      av M f * (1 - c / p) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ∑ i ∈ range (M * p), f i = p * ∑ j ∈ range M, f j := by
    have := hf.sum_mul 0 p; simpa only [zero_add] using this
  have h2 : ∑ i ∈ range (M * p), (f i * if (p : ℤ) ∣ (i : ℤ) then c else 0) =
      c * ∑ j ∈ range M, f j := by
    rw [mul_comm M p, sum_range_mul' (fun i : ℕ => f i * if (p : ℤ) ∣ (i : ℤ) then c else 0),
      ← hf.sum_mul_left hpM, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single_of_mem 0 (mem_range.2 hp)]
    · rw [if_pos (by push_cast; simp)]; push_cast; rw [add_zero, mul_comm]
    · intro k hk hk0
      rw [if_neg, mul_zero]
      intro h
      have : (p : ℤ) ∣ (k : ℤ) := by
        have h3 : ((p * j + k : ℕ) : ℤ) = p * j + k := by push_cast; ring
        rw [h3] at h
        exact (Int.dvd_add_right (Dvd.intro _ rfl)).1 h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (by exact_mod_cast this)
      have := mem_range.1 hk; omega
  rw [av, av]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [h1, h2]
  push_cast; field_simp

/-- The factor which belongs to a finite set of primes. -/
noncomputable def sv (Q : Finset ℕ) (c : ℕ → ℝ) (i : ℤ) : ℝ :=
  ∏ p ∈ Q, (1 - if (p : ℤ) ∣ i then c p else 0)

theorem per_sv (Q : Finset ℕ) (c : ℕ → ℝ) : Per (∏ p ∈ Q, p) (sv Q c) := by
  intro x
  refine prod_congr rfl fun p hp => ?_
  have h : (p : ℤ) ∣ ((∏ p ∈ Q, p : ℕ) : ℤ) := by exact_mod_cast dvd_prod_of_mem _ hp
  have : (p : ℤ) ∣ x + ((∏ p ∈ Q, p : ℕ) : ℤ) ↔ (p : ℤ) ∣ x :=
    ⟨fun h' => (dvd_add_left h).1 h', fun h' => dvd_add h' h⟩
  simp only [this]

theorem sv_nonneg {Q : Finset ℕ} {c : ℕ → ℝ} (hc : ∀ p ∈ Q, c p ≤ 1) (i : ℤ) : 0 ≤ sv Q c i :=
  prod_nonneg fun p hp => by have := hc p hp; split_ifs <;> linarith

/-- The sieve: `f` has the period `M`, and the primes in `Q` do not divide `M`. -/
theorem Per.sieve (hf : Per M f) (hM : 0 < M) (c : ℕ → ℝ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (hQM : ∀ p ∈ Q, Nat.Coprime p M) :
    Per (M * ∏ p ∈ Q, p) (fun i => f i * sv Q c i) ∧
      av (M * ∏ p ∈ Q, p) (fun i => f i * sv Q c i) = av M f * ∏ p ∈ Q, (1 - c p / p) := by
  classical
  refine ⟨(hf.nat_mul _).mul ?_, ?_⟩
  · rw [mul_comm]; exact (per_sv Q c).nat_mul _
  induction Q using Finset.induction_on with
  | empty => simp [sv]
  | insert q Q hq ih =>
    have hQ' : ∀ p ∈ Q, p.Prime := fun p hp => hQ p (mem_insert_of_mem hp)
    have hQM' : ∀ p ∈ Q, Nat.Coprime p M := fun p hp => hQM p (mem_insert_of_mem hp)
    have hq' := hQ q (mem_insert_self _ _)
    have pos : 0 < M * ∏ p ∈ Q, p := Nat.mul_pos hM (prod_pos fun p hp => (hQ' p hp).pos)
    have cop : Nat.Coprime q (M * ∏ p ∈ Q, p) := by
      refine Nat.Coprime.mul_right (hQM q (mem_insert_self _ _)) (Nat.coprime_prod_right_iff.2 fun p hp => ?_)
      exact (Nat.coprime_primes hq' (hQ' p hp)).2 fun h => hq (h ▸ hp)
    have per : Per (M * ∏ p ∈ Q, p) (fun i => f i * sv Q c i) :=
      (hf.nat_mul _).mul (by rw [mul_comm]; exact (per_sv Q c).nat_mul _)
    have := per.sieve_step pos hq'.pos cop (c q)
    rw [ih hQ' hQM'] at this
    rw [prod_insert hq, prod_insert hq]
    have e : (fun i => f i * sv (insert q Q) c i) =
        fun i => f i * sv Q c i * (1 - if (q : ℤ) ∣ i then c q else 0) := by
      funext i; rw [sv, prod_insert hq, ← sv]; ring
    rw [e, show M * (q * ∏ p ∈ Q, p) = M * (∏ p ∈ Q, p) * q by ring, this]; ring

end KHoles
