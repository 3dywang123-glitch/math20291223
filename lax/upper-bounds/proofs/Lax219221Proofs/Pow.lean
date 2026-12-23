import Lax219221.Caps
import Lax219221.OneLineHoles
import Lax219221.Position
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221Proofs.Even
import Lax219221Proofs.Block
import Lax219221Proofs.OddFTail

/-!
# Proposition 14: `t` is a power of two
-/

namespace Lax219221Proofs

open Lax219221.Caps Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
open Lax219221.PowersOfTwo (B)
open Polynomial Finset

variable (K : Kind) (τ : Signature)

/-- An upper chain without interior vertices is the only one if no number lies above `0 t`. -/
theorem U_eq_one {t : ℤ} (h : ∀ k, 0 < k → k < t → ¬Above K τ 0 k t) : U K τ t = 1 := by
  have : U K τ t = (1 + X) ^ (∅ : Finset ℤ).card := by
    refine U_eq_pow K τ ⟨by simp, fun k k1 k2 k3 => absurd k3 (h k k1 k2)⟩ fun z hz => ?_
    obtain ⟨z1, z2, z3⟩ := hz.1 z (by simp)
    exact absurd z3 (h z z1 z2)
  simpa using this

theorem s_even {k : ℤ} (hk : k % 2 = 0) : τ.s 0 k = τ.s 0 0 := τ.s0_eq (by omega)

theorem s_odd {k : ℤ} (hk : k % 2 = 1) : τ.s 0 k = -τ.s 0 0 := τ.s0_neg (by omega)

/-- If all signs at `0` are `1`, every number lies below `0 2^(n+1)`. -/
theorem below_of_all {n : ℕ} (h : ∀ j ≤ n, τ.s j 0 = 1) {k : ℤ} (k1 : 0 < k)
    (k2 : k < 2 ^ (n + 1)) : Below K τ 0 k (2 ^ (n + 1)) := by
  have hodd : ∀ m : ℕ, k % 2 = 1 → τ.s 0 0 = 1 → k < 2 ^ (m + 1) → Below K τ 0 k (2 ^ (m + 1)) := by
    intro m hk h0 hm
    refine below_of_low K τ k1 hm h0 (by rw [s_odd τ hk, h0]) ?_
    rw [s_even τ (by rw [pow_succ]; omega), h0]
  induction n generalizing K τ k with
  | zero =>
    rw [zero_add, pow_one] at k2
    exact hodd 0 (by omega) (h 0 le_rfl) (by norm_num; omega)
  | succ n ih =>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
      rw [pow_succ] at k2
      have := (below_two K τ 0 k' (2 ^ (n + 1))).2 (ih K.next (τ.half 0) (fun j hj => by
        simpa using h (j + 1) (by omega)) (k := k') (by omega) (by omega) fun m hk h0 hm => by
          refine below_of_low _ _ (by omega) hm h0 (by rw [s_odd _ hk, h0]) ?_
          rw [s_even _ (by rw [pow_succ]; omega), h0])
      rw [mul_zero] at this
      rwa [show (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring]
    · exact hodd _ hk (h 0 (by omega)) k2

/-- `2^j` lies above `0 2^s` if `τ_j(0) = -1`. -/
theorem above_pow {j s : ℕ} (hj : j < s) (h : τ.s j 0 = -1) : Above K τ 0 (2 ^ j) (2 ^ s) := by
  induction j generalizing K τ s with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    have h1 : (1 : ℤ) < 2 ^ (n + 1) := by
      have : (0 : ℤ) < 2 ^ n := by positivity
      rw [pow_succ]; omega
    refine above_of_high K τ (by simp) (by simpa using h1) h ?_ ?_
    · rw [s_odd τ (by simp), h]; rfl
    · rw [s_even τ (by rw [pow_succ]; omega), h]
  | succ j ih =>
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    have := (above_two K τ 0 (2 ^ j) (2 ^ n)).2
      (ih K.next (τ.half 0) (s := n) (by omega) (by simpa using h))
    rw [mul_zero] at this
    rwa [show (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n by ring, show (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j by ring]

/-- There are no odd interior vertices if one of the classes `C_j`, `j ≥ 1`, lies above. -/
theorem even_of_pow {n j : ℕ} (h0 : τ.s 0 0 = -1) (hj : j ≤ n) (h : τ.s (j + 1) 0 = -1) :
    ∀ z, UpperChain K τ (2 * 2 ^ (n + 1)) {z} → z % 2 = 0 := by
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  have hp' : (2 : ℤ) ^ j < 2 ^ (n + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hab := above_pow K τ (j := j + 1) (s := n + 1 + 1) (by omega) h
  rw [show (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring,
    show (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j by ring] at hab
  have hn : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
  by_cases hK : K = .F
  · subst hK
    cases j with
    | succ i =>
      have hi : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by ring
      exact even_of_witness .F τ h0 (by omega) (by omega) hab (lead_four .F τ (by omega))
        (lead_four .F τ (by omega)) (by omega)
    | zero =>
      intro z hz
      by_contra hz2
      obtain ⟨z1, z2, -, z4⟩ := hz.block
      have a := lead_high .F τ (k := z) (by rw [s_odd τ (by omega), h0]; rfl)
      have g0 : lead .F τ 0 = -3 := by
        simp only [zero_add] at h
        simp [lead, Lax219221.Signatures.coeff, h0, h]
      have gt := lead_four .F τ (i := 0) (j := 2 * 2 ^ (n + 1)) (by omega)
      rw [g0] at gt
      have g2 : ∀ k, k % 4 = 2 → lead .F τ k = -1 := fun k hk => by
        rw [leadF_two τ (i := 0) (by omega), h0, g0]; norm_num
      have ht4 : (2 : ℤ) * 2 ^ (n + 1) % 4 = 0 := by omega
      generalize (2 : ℤ) * 2 ^ (n + 1) = t at *
      rcases (by omega : z % 4 = 1 ∨ z % 4 = 3) with hz4 | hz4
      · have := z4 (z + 1) (by omega) (by omega)
          (by simp only [D, g0, gt, g2 (z + 1) (by omega)]; omega)
        simp only [D, g0, gt, g2 (z + 1) (by omega)] at this
        generalize lead .F τ z = g at *
        obtain h | h | h : g = 1 ∨ g = 2 ∨ g = 3 := by omega
        all_goals subst h; omega
      · have := z4 (z - 1) (by omega) (by omega)
          (by simp only [D, g0, gt, g2 (z - 1) (by omega)]; omega)
        simp only [D, g0, gt, g2 (z - 1) (by omega)] at this
        generalize lead .F τ z = g at *
        obtain h | h | h : g = 1 ∨ g = 2 ∨ g = 3 := by omega
        all_goals subst h; omega
  · exact even_of_witness K τ h0 (by omega) (by omega) hab (lead_two_of_ne K τ hK (by omega))
      (lead_two_of_ne K τ hK (by omega)) (by omega)

/-- If all signs at `0` are `-1`, the only interior vertex of upper chains is `2^n`. -/
theorem U_all_neg {n : ℕ} (h : ∀ j ≤ n, τ.s j 0 = -1) : U K τ (2 ^ (n + 1)) = 1 + X := by
  induction n generalizing K τ with
  | zero =>
    have : U K τ 2 = (1 + X) ^ ({1} : Finset ℤ).card := ?_
    · simpa using this
    refine U_eq_pow K τ ⟨fun k hk => ?_, fun k k1 k2 k3 p hp q hq k4 k5 => ?_⟩ fun z hz => ?_
    · rw [mem_singleton] at hk
      subst hk
      refine ⟨by norm_num, by norm_num, ?_⟩
      simpa using above_pow K τ (j := 0) (s := 1) (by omega) (h 0 le_rfl)
    · obtain rfl : k = 1 := by omega
      simp only [mem_insert, mem_singleton] at hp hq
      obtain rfl : p = 0 := by omega
      obtain rfl : q = 2 := by omega
      exact k3
    · obtain ⟨z1, z2, -⟩ := hz.1 z (by simp)
      rw [mem_singleton]; omega
  | succ n ih =>
    rw [show (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring,
      U_half K τ (Or.inr (even_of_pow K τ (h 0 (by omega)) (Nat.zero_le n) (h 1 (by omega))))]
    exact ih K.next (τ.half 0) fun j hj => by simpa using h (j + 1) (by omega)

open Classical in
/-- If the upper chains correspond to the caps in an interval. -/
theorem U_eq_block {t c π : ℤ} {N : ℕ} (hπ : 0 < π) (K' : Kind) (σ : Signature)
    (h1 : ∀ S, UpperChain K τ t S → ∀ k ∈ S, ∃ i : ℤ, 0 ≤ i ∧ i < N ∧ k = c + π * i)
    (h2 : ∀ S : Finset ℤ, (∀ i ∈ S, 0 ≤ i ∧ i < N) →
      (UpperChain K τ t (S.image fun i => c + π * i) ↔ IsCap K' σ (S : Set ℤ))) :
    U K τ t = ∑ S ∈ blockCaps K' σ N, X ^ S.card := by
  have hf : Function.Injective fun i : ℤ => c + π * i := fun a b h => by
    have : π * a = π * b := by simpa using h
    exact mul_left_cancel₀ hπ.ne' this
  rw [← sum_image_family hf (blockCaps K' σ N), U]
  congr 1
  ext S
  rw [mem_upChains, mem_image]
  constructor
  · intro hS
    have hS' : ((Ico (0 : ℤ) N).filter fun i => c + π * i ∈ S).image (fun i => c + π * i) = S := by
      ext k
      simp only [mem_image, mem_filter, mem_Ico]
      constructor
      · rintro ⟨i, ⟨-, h⟩, rfl⟩; exact h
      · intro hk
        obtain ⟨i, h3, h4, rfl⟩ := h1 S hS k hk
        exact ⟨i, ⟨⟨h3, h4⟩, hk⟩, rfl⟩
    refine ⟨_, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩, hS'⟩
    refine (h2 _ fun i hi => mem_Ico.1 (mem_filter.1 hi).1).1 ?_
    rw [hS']; exact hS
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨h3, h4⟩ := mem_filter.1 hT
    exact (h2 T fun i hi => mem_Ico.1 (mem_powerset.1 h3 hi)).2 h4

/-- The numbers above `0 t` are the odd ones if only `τ_0(0)` is `-1`. -/
theorem above_iff_odd {n : ℕ} (h0 : τ.s 0 0 = -1) (h : ∀ j ≤ n, τ.s (j + 1) 0 = 1) {k : ℤ}
    (k1 : 0 < k) (k2 : k < 2 * 2 ^ (n + 1)) : Above K τ 0 k (2 * 2 ^ (n + 1)) ↔ k % 2 = 1 := by
  constructor
  · intro hk
    by_contra hk2
    obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
    have := (below_two K τ 0 k' (2 ^ (n + 1))).2 (below_of_all K.next (τ.half 0)
      (fun j hj => by simpa using h j hj) (by omega) (by omega))
    rw [mul_zero] at this
    exact hk.asymm this
  · intro hk
    exact above_of_high K τ k1 k2 h0 (by rw [s_odd τ hk, h0]; rfl)
      (by rw [s_even τ (by omega), h0])

theorem U_leaf_G (hK : K ≠ .F) {n : ℕ} (h0 : τ.s 0 0 = -1) (h : ∀ j ≤ n, τ.s (j + 1) 0 = 1) :
    U K τ (2 * 2 ^ (n + 1)) = B (n + 1) := by
  rw [← blockCaps_sum K.next (τ.half 1) (n + 1)]
  have hN : ((2 ^ (n + 1) : ℕ) : ℤ) = 2 ^ (n + 1) := by push_cast; rfl
  have hab := fun k => above_iff_odd K τ h0 h (k := k)
  have hp : (0 : ℤ) < 2 ^ (n + 1) := by positivity
  refine U_eq_block K τ (c := 1) (π := 2) (by norm_num) K.next (τ.half 1) ?_ ?_
  · intro S hS k hk
    obtain ⟨k1, k2, k3⟩ := hS.1 k hk
    have := (hab k k1 k2).1 k3
    exact ⟨k / 2, by omega, by omega, by omega⟩
  · intro S hS
    rw [hN] at hS
    constructor
    · intro H i hi j hj hij k hik hkj
      have h3 := hS i (mem_coe.1 hi)
      have h4 := hS j (mem_coe.1 hj)
      refine (above_half K τ 1 i k j).1 (H.2 _ (by omega) (by omega)
        ((hab _ (by omega) (by omega)).2 (by omega)) _ ?_ _ ?_ (by omega) (by omega))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_coe.1 hi)))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_coe.1 hj)))
    · intro H
      refine ⟨fun k hk => ?_, fun k k1 k2 k3 p hp q hq k4 k5 => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
        have := hS i hi
        exact ⟨by omega, by omega, (hab _ (by omega) (by omega)).2 (by omega)⟩
      · have hk := (hab k k1 k2).1 k3
        have g0 : ∀ k, k % 2 = 0 → lead K τ k = -1 := fun k hk => by
          have : lead K τ k = τ.s 0 k := by cases K <;> simp_all [lead, Lax219221.Signatures.coeff]
          rw [this, s_even τ hk, h0]
        have g1 : ∀ k, k % 2 = 1 → lead K τ k = 1 := fun k hk => by
          have : lead K τ k = τ.s 0 k := by cases K <;> simp_all [lead, Lax219221.Signatures.coeff]
          rw [this, s_odd τ hk, h0]; rfl
        have hm : ∀ p ∈ insert 0 (insert (2 * 2 ^ (n + 1)) (S.image fun i => 1 + 2 * i)),
            p % 2 = 0 ∨ ∃ i ∈ S, p = 1 + 2 * i := by
          intro p hp
          simp only [mem_insert, mem_image] at hp
          rcases hp with rfl | rfl | ⟨i, hi, rfl⟩
          · exact Or.inl rfl
          · exact Or.inl (by omega)
          · exact Or.inr ⟨i, hi, rfl⟩
        rcases hm p hp with a | ⟨i, hi, rfl⟩ <;> rcases hm q hq with b | ⟨j, hj, rfl⟩
        · refine above_of_lead K τ ?_
          simp only [D, g0 p a, g0 q b, g1 k hk]; omega
        · refine above_of_lead K τ ?_
          simp only [D, g0 p a, g1 (1 + 2 * j) (by omega), g1 k hk]; omega
        · refine above_of_lead K τ ?_
          simp only [D, g0 q b, g1 (1 + 2 * i) (by omega), g1 k hk]; omega
        · obtain ⟨k', rfl⟩ : ∃ k', k = 1 + 2 * k' := ⟨k / 2, by omega⟩
          exact (above_half K τ 1 i k' j).2
            (H i (mem_coe.2 hi) j (mem_coe.2 hj) (by omega) k' (by omega) (by omega))

/-- The case of two interior vertices, one near and one far (`μ = 1`). -/
theorem U_leaf_F_one (h0 : τ.s 0 0 = -1) (h : τ.s 1 0 = 1) : U .F τ (2 * 2 ^ 1) = B 1 := by
  have hB : B 1 = (1 + X) ^ 2 := by
    have : (C 2 : ℚ[X]) = 2 := map_ofNat C 2
    rw [B]; norm_num [this]; ring
  have h2 : ({1, 3} : Finset ℤ).card = 2 := by decide
  have g0 : lead .F τ 0 = -1 := by simp [lead, Lax219221.Signatures.coeff, h0, h]
  have g4 : lead .F τ 4 = -1 := by rw [lead_four .F τ (i := 0) (by norm_num), g0]
  have a1 := lead_high .F τ (k := 1) (by rw [s_odd τ (by norm_num), h0]; rfl)
  have a3 := lead_high .F τ (k := 3) (by rw [s_odd τ (by norm_num), h0]; rfl)
  have hab := fun k => above_iff_odd .F τ (n := 0) h0
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact h) (k := k)
  norm_num at hab ⊢
  rw [hB, ← h2]
  refine U_eq_pow .F τ ⟨fun k hk => ?_, fun k k1 k2 k3 p hp q hq k4 k5 => ?_⟩ fun z hz => ?_
  · rw [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨by norm_num, by norm_num, (hab 1 (by norm_num) (by norm_num)).2 (by norm_num)⟩
    · exact ⟨by norm_num, by norm_num, (hab 3 (by norm_num) (by norm_num)).2 (by norm_num)⟩
  · have hk := (hab k k1 k2).1 k3
    refine above_of_lead .F τ ?_
    simp only [mem_insert, mem_singleton] at hp hq
    obtain rfl | rfl : k = 1 ∨ k = 3 := by omega
    all_goals
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; omega)
        | (simp only [D, g0, g4]; omega)
  · obtain ⟨z1, z2, z3⟩ := hz.1 z (by simp)
    have := (hab z z1 z2).1 z3
    rw [mem_insert, mem_singleton]; omega

theorem U_leaf_F {n : ℕ} (h0 : τ.s 0 0 = -1) (h : ∀ j ≤ n + 1, τ.s (j + 1) 0 = 1) :
    U .F τ (2 * 2 ^ (n + 2)) = B (n + 1) := by
  have g0 : lead .F τ 0 = -1 := by
    have := h 0 (by omega)
    rw [zero_add] at this
    simp [lead, Lax219221.Signatures.coeff, h0, this]
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  have hn : (2 : ℤ) ^ (n + 2) = 4 * 2 ^ n := by ring
  have hn1 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
  have gt : lead .F τ (2 * 2 ^ (n + 2)) = -1 := by
    rw [lead_four .F τ (i := 0) (by omega), g0]
  have s1 : τ.s 0 1 = 1 := by rw [s_odd τ (by norm_num), h0]; rfl
  -- the class of the near elements
  obtain ⟨c, hc, gc⟩ : ∃ c : ℤ, (c = 1 ∨ c = 3) ∧ lead .F τ c = 1 := by
    rcases τ.sign 1 1 with h1 | h1
    · refine ⟨3, Or.inr rfl, ?_⟩
      rw [leadF_two τ (i := 1) (by norm_num), s1]
      simp [lead, Lax219221.Signatures.coeff, s1, h1]
    · exact ⟨1, Or.inl rfl, by simp [lead, Lax219221.Signatures.coeff, s1, h1]⟩
  have sc : τ.s 0 c = 1 := by rw [s_odd τ (by omega), h0]; rfl
  have gn : ∀ k, (k - c) % 4 = 0 → lead .F τ k = 1 := fun k hk => by
    rw [lead_four .F τ hk, gc]
  have gf : ∀ k, (k - c) % 4 = 2 → lead .F τ k = 3 := fun k hk => by
    rw [leadF_two τ hk, gc, sc]; norm_num
  have hab := fun k => above_iff_odd .F τ (n := n + 1) h0 h (k := k)
  rw [show n + 1 + 1 = n + 2 by ring] at hab
  rw [← blockCaps_sum .F ((τ.half c).half 0) (n + 1)]
  have hN : ((2 ^ (n + 1) : ℕ) : ℤ) = 2 ^ (n + 1) := by push_cast; rfl
  refine U_eq_block .F τ (c := c) (π := 4) (by norm_num) .F _ ?_ ?_
  · intro S hS k hk
    rw [hN]
    obtain ⟨k1, k2, k3⟩ := hS.1 k hk
    have ho := (hab k k1 k2).1 k3
    rcases (by omega : (k - c) % 4 = 0 ∨ (k - c) % 4 = 2) with hk4 | hk4
    · exact ⟨(k - c) / 4, by omega, by omega, by omega⟩
    · exfalso
      obtain ⟨-, -, -, z4⟩ := (hS.subset (singleton_subset_iff.2 hk)).block
      have ht8 : (8 : ℤ) ≤ 2 * 2 ^ (n + 2) := by omega
      generalize (2 : ℤ) * 2 ^ (n + 2) = t at *
      rcases (by omega : 5 ≤ k ∨ 5 ≤ t - k) with h5 | h5
      · have := z4 (k - 2) (by omega) (by omega)
          (by simp only [D, g0, gt, gn (k - 2) (by omega)]; omega)
        simp only [D, g0, gt, gn (k - 2) (by omega), gf k hk4] at this
        omega
      · have := z4 (k + 2) (by omega) (by omega)
          (by simp only [D, g0, gt, gn (k + 2) (by omega)]; omega)
        simp only [D, g0, gt, gn (k + 2) (by omega), gf k hk4] at this
        omega
  · intro S hS
    rw [hN] at hS
    constructor
    · intro H i hi j hj hij k hik hkj
      have h3 := hS i (mem_coe.1 hi)
      have h4 := hS j (mem_coe.1 hj)
      refine (above_quarter τ c i k j).1 (H.2 _ (by omega) (by omega)
        ((hab _ (by omega) (by omega)).2 (by omega)) _ ?_ _ ?_ (by omega) (by omega))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_coe.1 hi)))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_coe.1 hj)))
    · intro H
      refine ⟨fun k hk => ?_, fun k k1 k2 k3 p hp q hq k4 k5 => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
        have := hS i hi
        exact ⟨by omega, by omega, (hab _ (by omega) (by omega)).2 (by omega)⟩
      · have hk := (hab k k1 k2).1 k3
        have hm : ∀ p ∈ insert 0 (insert (2 * 2 ^ (n + 2)) (S.image fun i => c + 4 * i)),
            lead .F τ p = -1 ∨ ∃ i ∈ S, p = c + 4 * i := by
          intro p hp
          simp only [mem_insert, mem_image] at hp
          rcases hp with rfl | rfl | ⟨i, hi, rfl⟩
          · exact Or.inl g0
          · exact Or.inl gt
          · exact Or.inr ⟨i, hi, rfl⟩
        have hle : ∀ i, lead .F τ (c + 4 * i) = 1 := fun i => gn _ (by omega)
        rcases (by omega : (k - c) % 4 = 0 ∨ (k - c) % 4 = 2) with hk4 | hk4
        · rcases hm p hp with a | ⟨i, hi, rfl⟩ <;> rcases hm q hq with b | ⟨j, hj, rfl⟩
          · refine above_of_lead .F τ ?_
            simp only [D, a, b, gn k hk4]; omega
          · refine above_of_lead .F τ ?_
            simp only [D, a, hle, gn k hk4]; omega
          · refine above_of_lead .F τ ?_
            simp only [D, b, hle, gn k hk4]; omega
          · obtain ⟨k', rfl⟩ : ∃ k', k = c + 4 * k' := ⟨(k - c) / 4, by omega⟩
            exact (above_quarter τ c i k' j).2
              (H i (mem_coe.2 hi) j (mem_coe.2 hj) (by omega) k' (by omega) (by omega))
        · refine above_of_lead .F τ ?_
          rcases hm p hp with a | ⟨i, hi, rfl⟩ <;> rcases hm q hq with b | ⟨j, hj, rfl⟩
          · simp only [D, a, b, gf k hk4]; omega
          · simp only [D, a, hle, gf k hk4]; omega
          · simp only [D, b, hle, gf k hk4]; omega
          · simp only [D, hle, gf k hk4]; omega

/-- `B_μ` or `B_{μ-1}`, depending on whether level `0` is leading. -/
noncomputable def leaf (K : Kind) (μ : ℕ) : ℚ[X] := if K = .F ∧ 2 ≤ μ then B (μ - 1) else B μ

theorem U_leaf {n : ℕ} (h0 : τ.s 0 0 = -1) (h : ∀ j ≤ n, τ.s (j + 1) 0 = 1) :
    U K τ (2 * 2 ^ (n + 1)) = leaf K (n + 1) := by
  by_cases hK : K = .F
  · subst hK
    cases n with
    | zero => rw [leaf, if_neg (by omega)]; exact U_leaf_F_one τ h0 (h 0 le_rfl)
    | succ n => rw [leaf, if_pos ⟨rfl, by omega⟩]; exact U_leaf_F τ h0 h
  · rw [leaf, if_neg fun h => hK h.1]; exact U_leaf_G K τ hK h0 h

open Classical in
/-- The value of `U_t L_t` for `t = 2^(n+1)`, in terms of the signs `τ_j(0)`. -/
noncomputable def V : Kind → ℕ → Signature → ℚ[X]
  | _, 0, _ => 1 + X
  | K, n + 1, τ =>
    if ∀ j ≤ n, τ.s (j + 1) 0 = -τ.s 0 0 then (1 + X) * leaf K (n + 1) else V K.next n (τ.half 0)

theorem V_neg (n : ℕ) : V K n τ.neg = V K n τ := by
  induction n generalizing K τ with
  | zero => rfl
  | succ n ih =>
    rw [V, V, Signature.half_neg, ih]
    congr 1
    simp only [Signature.neg_s, neg_inj]

/-- Proposition 14 for a given signature. -/
theorem P_pow (n : ℕ) : P K τ (2 ^ (n + 1)) = V K n τ := by
  induction n generalizing K τ with
  | zero =>
    wlog h0 : τ.s 0 0 = -1 generalizing τ
    · rw [← P_neg, ← V_neg]
      exact this τ.neg (by simpa using (τ.sign 0 0).resolve_right h0)
    rw [P, U_all_neg K τ (n := 0) (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact h0), L, U_eq_one K τ.neg, V, mul_one]
    intro k k1 k2
    rw [not_above _ _ k1 k2]
    exact below_of_all K τ.neg (n := 0) (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp [h0]) k1 k2
  | succ n ih =>
    wlog h0 : τ.s 0 0 = -1 generalizing τ
    · rw [← P_neg, ← V_neg]
      exact this τ.neg (by simpa using (τ.sign 0 0).resolve_right h0)
    rw [show (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring, V]
    split_ifs with h
    · have h' : ∀ j ≤ n, τ.s (j + 1) 0 = 1 := fun j hj => by rw [h j hj, h0]; rfl
      rw [P, U_leaf K τ h0 h', L_half K τ h0, L, U_all_neg K.next (τ.half 0).neg, mul_comm]
      intro j hj
      simpa using h' j hj
    · obtain ⟨j, hj, hj'⟩ : ∃ j ≤ n, τ.s (j + 1) 0 = -1 := by
        by_contra hc
        refine h fun j hj => ?_
        rw [h0]
        exact ((τ.sign (j + 1) 0).resolve_right fun h1 => hc ⟨j, hj, h1⟩)
      rw [P, L_half K τ h0, U_half K τ (Or.inr (even_of_pow K τ h0 hj hj')), ← ih]; rfl

end Lax219221Proofs
