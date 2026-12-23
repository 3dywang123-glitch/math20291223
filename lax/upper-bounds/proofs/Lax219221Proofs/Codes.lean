import Lax219221.Constants
import Lax219221.HoleNumbers
import Lax219221.TwoLineSums
import Lax219221Proofs.Vertical

/-!
# The sum over the codes of the two-line holes
-/

namespace Lax219221Proofs

open Lax219221.TwoLineSums
open Lax219221.Constants (p c3 c)
open Lax219221.HoleNumbers (h)
open Finset

theorem hasSum_pairs {f : ℕ × ℕ → ℝ} {a b d : ℝ} (h1 : HasSum (fun e => f (0, e)) a)
    (h2 : HasSum (fun e => f (e + 1, 0)) b) (h3 : HasSum (fun x : ℕ × ℕ => f (x.1 + 1, x.2 + 1)) d) :
    HasSum f (a + b + d) := by
  have i1 : Function.Injective fun e : ℕ => ((0, e) : ℕ × ℕ) := fun a b h => by simpa using h
  have i2 : Function.Injective fun e : ℕ => ((e + 1, 0) : ℕ × ℕ) := fun a b h => by simpa using h
  have i3 : Function.Injective fun x : ℕ × ℕ => ((x.1 + 1, x.2 + 1) : ℕ × ℕ) := fun a b h => by
    simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
  have g1 : HasSum (fun q : ℕ × ℕ => if q.1 = 0 then f q else 0) a := by
    rw [← i1.hasSum_iff]
    · convert h1 using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
      funext e; simp
    · rintro ⟨x, y⟩ h
      rw [if_neg]
      rintro (rfl : x = 0)
      exact h ⟨y, rfl⟩
  have g2 : HasSum (fun q : ℕ × ℕ => if q.1 ≠ 0 ∧ q.2 = 0 then f q else 0) b := by
    rw [← i2.hasSum_iff]
    · convert h2 using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
      funext e; simp
    · rintro ⟨x, y⟩ h
      rw [if_neg]
      rintro ⟨h4, (rfl : y = 0)⟩
      exact h ⟨x - 1, by simp only [Prod.mk.injEq, and_true]; simp only at h4; omega⟩
  have g3 : HasSum (fun q : ℕ × ℕ => if q.1 ≠ 0 ∧ q.2 ≠ 0 then f q else 0) d := by
    rw [← i3.hasSum_iff]
    · convert h3 using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
      funext e; simp
    · rintro ⟨x, y⟩ h
      rw [if_neg]
      rintro ⟨h4, h5⟩
      exact h ⟨(x - 1, y - 1), by simp only [Prod.mk.injEq]; simp only at h4 h5; omega⟩
  convert (g1.add g2).add g3 using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  funext q
  by_cases h4 : q.1 = 0 <;> by_cases h5 : q.2 = 0 <;> simp [h4, h5]

theorem sum_chs (c : ℕ) (f : ℕ → ℕ) : ∑ I ∈ chs (c + 2), f I.card = f 2 + f 3 := by
  have h1 : (0 : ℤ) < 2 ^ c := by positivity
  have h2 : (2 : ℤ) ^ (c + 1) = 2 * 2 ^ c := pow_succ' _ _
  have c2 : ({0, 2 ^ (c + 1)} : Finset ℤ).card = 2 := card_pair (by omega)
  have c3 : ({0, 2 ^ c, 2 ^ (c + 1)} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem, card_pair (by omega)]
    simp only [mem_insert, mem_singleton]; omega
  have ne : ({0, 2 ^ (c + 1)} : Finset ℤ) ≠ {0, 2 ^ c, 2 ^ (c + 1)} := fun h => by
    rw [h, c3] at c2; omega
  rw [chs, sum_pair ne, c2, c3]

theorem sum_chs_zero (f : ℕ → ℕ) : ∑ I ∈ chs 0, f I.card = f 1 := by simp [chs]

theorem sum_chs_one (f : ℕ → ℕ) : ∑ I ∈ chs 1, f I.card = f 2 := by
  rw [chs, sum_singleton, card_pair (by norm_num)]

theorem mu_eq (k c c' : ℕ) :
    mu k c c' = ∑ I ∈ chs c, ∑ J ∈ chs c', if I.card + J.card = k then 1 else 0 := by
  rw [mu, card_filter, sum_product]

/-- The multiplicities, if one line contains one, two or more points. -/
def m1 (k : ℕ) : ℕ := (if 1 + 2 = k then 1 else 0) + if 1 + 3 = k then 1 else 0

def m2 (k : ℕ) : ℕ := (if 2 + 2 = k then 1 else 0) + if 2 + 3 = k then 1 else 0

def m3 (k : ℕ) : ℕ := m2 k + ((if 3 + 2 = k then 1 else 0) + if 3 + 3 = k then 1 else 0)

theorem mu_zero (k c : ℕ) : mu k 0 (c + 2) = m1 k := by
  rw [mu_eq, sum_congr rfl fun I _ => sum_chs c fun j => if I.card + j = k then 1 else 0]
  exact sum_chs_zero fun i => (if i + 2 = k then 1 else 0) + if i + 3 = k then 1 else 0

theorem mu_one (k c : ℕ) : mu k 1 (c + 2) = m2 k := by
  rw [mu_eq, sum_congr rfl fun I _ => sum_chs c fun j => if I.card + j = k then 1 else 0]
  exact sum_chs_one fun i => (if i + 2 = k then 1 else 0) + if i + 3 = k then 1 else 0

theorem mu_two (k c c' : ℕ) : mu k (c' + 2) (c + 2) = m3 k := by
  rw [mu_eq, sum_congr rfl fun I _ => sum_chs c fun j => if I.card + j = k then 1 else 0]
  exact sum_chs c' fun i => (if i + 2 = k then 1 else 0) + if i + 3 = k then 1 else 0

theorem mu_comm (k c c' : ℕ) : mu k c c' = mu k c' c := by
  rw [mu_eq, mu_eq, sum_comm]
  simp only [add_comm]

theorem mu_le (k c c' : ℕ) : mu k c c' ≤ 4 := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (card_chs c) (card_chs c')

/-- The limit for the codes `q`, without the factor `p`. -/
noncomputable def cC (k : ℕ) (q : ℕ × ℕ) : ℝ :=
  if q.1 ≤ 1 ∧ q.2 ≤ 1 then 0 else (mu k q.1 q.2 : ℝ) *
    ((1 / 2) ^ (q.1 - 1) * (1 / 2) ^ (q.2 - 1) * omega (sn q.1) (sn q.2))

theorem sn_succ (c : ℕ) : ((sn (c + 1) : ℕ) : ℝ) = 2 ^ c := by simp [sn]

theorem row' : HasSum (fun e => term (0, e + 1)) (6 / 7) := by
  have := (hasSum_nat_add_iff' 1).2 row
  convert this using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  rw [sum_range_one, term_zero]; norm_num

/-- The contribution of the two-line holes to `κ_k`. -/
noncomputable def kap (k : ℕ) : ℝ := 2 * m1 k + 12 / 7 * m2 k + 26 / 49 * m3 k

theorem hasSum_cC (k : ℕ) : HasSum (cC k) (kap k) := by
  have a1 : ∀ e, cC k (0, e + 2) = m1 k * ((1 / 2 : ℝ) ^ (e + 1) * omega 0 (2 ^ (e + 1))) := fun e => by
    unfold cC
    rw [if_neg (by simp only; omega), mu_zero, show e + 2 = e + 1 + 1 by ring, sn_succ]
    simp [sn]
  have a2 : ∀ e, cC k (e + 2, 0) = m1 k * ((1 / 2 : ℝ) ^ (e + 1) * omega 0 (2 ^ (e + 1))) := fun e => by
    unfold cC
    rw [if_neg (by simp only; omega), mu_comm, mu_zero, show e + 2 = e + 1 + 1 by ring, sn_succ, omega_comm]
    simp [sn]
  have b1 : ∀ e, cC k (1, e + 2) = m2 k * term (0, e + 1) := fun e => by
    unfold cC term
    rw [if_neg (by simp only; omega), mu_one, show e + 2 = e + 1 + 1 by ring, sn_succ]
    simp [sn]
  have b2 : ∀ e, cC k (e + 2, 1) = m2 k * term (0, e + 1) := fun e => by
    unfold cC term
    rw [if_neg (by simp only; omega), mu_comm, mu_one, show e + 2 = e + 1 + 1 by ring, sn_succ, omega_comm]
    simp [sn]
  have b3 : ∀ x : ℕ × ℕ, cC k (x.1 + 2, x.2 + 2) = m3 k * term (x.1 + 1, x.2 + 1) := fun x => by
    unfold cC term
    rw [if_neg (by simp only; omega), mu_two, show x.1 + 2 = x.1 + 1 + 1 by ring,
      show x.2 + 2 = x.2 + 1 + 1 by ring, sn_succ, sn_succ]
    simp
  have z : ∀ c c', c ≤ 1 → c' ≤ 1 → cC k (c, c') = 0 := fun c c' h h' => by
    unfold cC; rw [if_pos ⟨h, h'⟩]
  have h1 : HasSum (fun e => cC k (0, e)) (m1 k) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [a1, sum_range_succ, sum_range_zero, z 0 0 (by norm_num) (by norm_num),
      z 0 1 (by norm_num) le_rfl]
    convert sigma_13.mul_left (m1 k : ℝ) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl)); ring
  have h2 : HasSum (fun e => cC k (e + 1, 0)) (m1 k) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [add_assoc, Nat.reduceAdd, a2, sum_range_succ, sum_range_zero, zero_add,
      z 1 0 le_rfl (by norm_num)]
    convert sigma_13.mul_left (m1 k : ℝ) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl)); ring
  have h3 : HasSum (fun e => cC k (0 + 1, e + 1)) (m2 k * (6 / 7)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [add_assoc, Nat.reduceAdd, b1, sum_range_succ, sum_range_zero, zero_add,
      z 1 1 le_rfl le_rfl]
    convert row'.mul_left (m2 k : ℝ) using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl)); ring
  have h4 : HasSum (fun e => cC k (e + 1 + 1, 0 + 1)) (m2 k * (6 / 7)) := by
    simp only [add_assoc, Nat.reduceAdd, zero_add, b2]
    exact row'.mul_left _
  have h5 : HasSum (fun x : ℕ × ℕ => cC k (x.1 + 1 + 1, x.2 + 1 + 1)) (m3 k * (26 / 49)) := by
    simp only [add_assoc, Nat.reduceAdd, b3]
    have s : Summable fun x : ℕ × ℕ => term (x.1 + 1, x.2 + 1) := by
      simp only [term_succ]; exact summable_term.mul_left _
    have := s.hasSum
    rw [sigma.2.2] at this
    exact this.mul_left _
  convert hasSum_pairs h1 h2 (hasSum_pairs (f := fun x : ℕ × ℕ => cC k (x.1 + 1, x.2 + 1)) h3 h4 h5)
    using 1 <;> (try (show (_ : AddCommMonoid ℝ) = _; rfl))
  unfold kap; ring

theorem summable_half : Summable fun e : ℕ => (1 / 2 : ℝ) ^ (e - 1) := by
  rw [← summable_nat_add_iff 1]
  simpa using summable_geometric_two

/-- The sum over all codes. -/
theorem lim_codes (k : ℕ) : Lim (fun K τ => ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2)
    (p * kap k) := by
  have hp : 0 ≤ p := by unfold p; positivity
  have w0 : ∀ q : ℕ × ℕ, 0 ≤ omega (sn q.1) (sn q.2) := fun q => by
    unfold omega
    have h1 : (0 : ℝ) ≤ sn q.1 := Nat.cast_nonneg _
    have h2 := le_max_left (sn q.1 : ℝ) (sn q.2)
    have h3 := min_le_left (sn q.1 : ℝ) (sn q.2)
    exact div_nonneg (by linarith) (by positivity)
  have key := Lim.tsum (F := fun (q : ℕ × ℕ) K τ => if q.1 ≤ 1 ∧ q.2 ≤ 1 then 0 else
      (mu k q.1 q.2 : ℝ) * g2 K τ q.1 q.2)
    (b := fun q => 16 * ((1 / 2) ^ (q.1 - 1) * (1 / 2) ^ (q.2 - 1))) (c := fun q => p * cC k q)
    (fun K => range (K + 1) ×ˢ range (K + 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [tsum_mul_left, (hasSum_cC k).tsum_eq] at key
    refine key.mono (fun K τ => le_of_eq ?_) le_rfl
    rw [cds, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : q.1 ≤ 1 ∧ q.2 ≤ 1 <;> simp [h]
  · intro q
    by_cases h : q.1 ≤ 1 ∧ q.2 ≤ 1
    · simp only [cC, if_pos h, mul_zero]; exact Lim.zero
    · simp only [cC, if_neg h]
      refine ((lim_two h).const_mul (Nat.cast_nonneg (mu k q.1 q.2))).mono (fun _ _ => le_rfl)
        (le_of_eq (by ring))
  · exact ((summable_half.mul_of_nonneg summable_half (fun _ => by positivity)
      fun _ => by positivity)).mul_left _
  · exact (hasSum_cC k).summable.mul_left _
  · intro q
    refine mul_nonneg hp ?_
    unfold cC
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (w0 q))
  · intro q K τ
    split_ifs with h
    · positivity
    · have h1 := g2_le h K τ
      have h2 : (mu k q.1 q.2 : ℝ) ≤ 4 := by exact_mod_cast mu_le k q.1 q.2
      refine (mul_le_mul h2 h1 (g2_nonneg _ _ _ _) (by norm_num)).trans (le_of_eq (by ring))
  · intro q K τ
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (g2_nonneg _ _ _ _)

end Lax219221Proofs
