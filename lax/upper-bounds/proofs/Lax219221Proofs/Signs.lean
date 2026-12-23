import Lax219221.Constants
import Lax219221.HoleNumbers
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.LimOne

/-!
# Signs of a signature on a full period

The signs of different levels are independent. This gives the upper limits for the one-line holes
with `t + 1` lattice points and for the three-line holes.
-/

namespace Lax219221Proofs

open Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (c3 c)
open Lax219221.HoleNumbers (h)
open Lax219221.PowersOfTwo (B)
open Finset

theorem sign_count (τ : Signature) (ε : ℕ → ℤ) (hε : ∀ l, ε l = 1 ∨ ε l = -1) (R : ℕ)
    (Λ : Finset ℕ) (hΛ : Λ ⊆ range R) :
    ((range (2 ^ R)).filter fun x : ℕ => ∀ l ∈ Λ, τ.s l x = ε l).card * 2 ^ Λ.card = 2 ^ R := by
  induction R generalizing Λ with
  | zero =>
    obtain rfl : Λ = ∅ := by simpa using hΛ
    simp
  | succ R ih =>
    have h1 := ih (Λ.erase R) (fun l hl => by
      have a := mem_range.1 (hΛ (mem_of_mem_erase hl))
      have b := ne_of_mem_erase hl
      rw [mem_range]; omega)
    have per : ∀ l < R, ∀ x : ℕ, τ.s l ((2 ^ R + x : ℕ) : ℤ) = τ.s l x := fun l hl x =>
      τ.s_eq (Int.emod_eq_zero_of_dvd (by push_cast; simpa using pow_dvd_pow 2 hl))
    have top : ∀ x : ℕ, τ.s R ((2 ^ R + x : ℕ) : ℤ) = -τ.s R x := fun x => by
      have := τ.anti R x; push_cast; rwa [add_comm]
    have c1 : ((range (2 ^ (R + 1))).filter fun x : ℕ => ∀ l ∈ Λ, τ.s l x = ε l).card =
        ∑ x ∈ range (2 ^ R), ((if ∀ l ∈ Λ, τ.s l (x : ℕ) = ε l then 1 else 0) +
          if ∀ l ∈ Λ, τ.s l ((2 ^ R + x : ℕ) : ℤ) = ε l then 1 else 0) := by
      rw [card_filter, pow_succ, mul_two, sum_range_add, sum_add_distrib]
    by_cases hR : R ∈ Λ
    · have e : ∀ (x : ℤ), (∀ l ∈ Λ, τ.s l x = ε l) ↔
          (τ.s R x = ε R ∧ ∀ l ∈ Λ.erase R, τ.s l x = ε l) := fun x => by
        constructor
        · exact fun h => ⟨h R hR, fun l hl => h l (mem_of_mem_erase hl)⟩
        · rintro ⟨h, h'⟩ l hl
          by_cases hl' : l = R
          · rw [hl']; exact h
          · exact h' l (mem_erase.2 ⟨hl', hl⟩)
      have c2 : ((range (2 ^ (R + 1))).filter fun x : ℕ => ∀ l ∈ Λ, τ.s l x = ε l).card =
          ((range (2 ^ R)).filter fun x : ℕ => ∀ l ∈ Λ.erase R, τ.s l x = ε l).card := by
        rw [c1, card_filter]
        refine sum_congr rfl fun x _ => ?_
        have e' : (∀ l ∈ Λ.erase R, τ.s l ((2 ^ R + x : ℕ) : ℤ) = ε l) ↔
            ∀ l ∈ Λ.erase R, τ.s l x = ε l := forall₂_congr fun l hl => by
          have a := mem_range.1 (hΛ (mem_of_mem_erase hl))
          have b := ne_of_mem_erase hl
          rw [per l (by omega)]
        simp only [e, e', top]
        by_cases h : ∀ l ∈ Λ.erase R, τ.s l x = ε l
        · rw [if_congr (and_iff_left h) rfl rfl, if_congr (and_iff_left h) rfl rfl, if_pos h]
          rcases hε R with h1 | h1 <;> rcases τ.sign R x with h2 | h2 <;> rw [h1, h2] <;> norm_num
        · rw [if_neg fun c => h c.2, if_neg fun c => h c.2, if_neg h]
      have c3 : Λ.card = (Λ.erase R).card + 1 := (card_erase_add_one hR).symm
      rw [c2, c3, pow_succ, ← mul_assoc, h1, pow_succ]
    · rw [erase_eq_of_notMem hR] at h1
      have c2 : ((range (2 ^ (R + 1))).filter fun x : ℕ => ∀ l ∈ Λ, τ.s l x = ε l).card =
          2 * ((range (2 ^ R)).filter fun x : ℕ => ∀ l ∈ Λ, τ.s l x = ε l).card := by
        rw [c1, card_filter, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have e' : (∀ l ∈ Λ, τ.s l ((2 ^ R + x : ℕ) : ℤ) = ε l) ↔
            ∀ l ∈ Λ, τ.s l x = ε l := forall₂_congr fun l hl => by
          have a := mem_range.1 (hΛ hl)
          have b : l ≠ R := fun h => hR (h ▸ hl)
          rw [per l (by omega)]
        rw [if_congr e' rfl rfl, two_mul]
      rw [c2, mul_assoc, h1, pow_succ]; ring

open Classical in
/-- The indicator function of a set of integers. -/
noncomputable def ind (A : ℤ → Prop) (x : ℤ) : ℝ := if A x then 1 else 0

theorem ind_nonneg (A : ℤ → Prop) (x : ℤ) : 0 ≤ ind A x := by unfold ind; split_ifs <;> norm_num

theorem ind_congr {A B : ℤ → Prop} {x y : ℤ} (h : A x ↔ B y) : ind A x = ind B y := by
  unfold ind
  by_cases hA : A x
  · rw [if_pos hA, if_pos (h.1 hA)]
  · rw [if_neg hA, if_neg fun hB => hA (h.2 hB)]

theorem per_sign (τ : Signature) {l R : ℕ} (h : l < R) (x : ℤ) :
    τ.s l (x + ((2 ^ R : ℕ) : ℤ)) = τ.s l x :=
  τ.s_eq (Int.emod_eq_zero_of_dvd (by push_cast; simpa using pow_dvd_pow 2 h))

theorem per_ind (τ : Signature) (ε : ℕ → ℤ) {R : ℕ} {Λ : Finset ℕ} (hΛ : Λ ⊆ range R) :
    Per (2 ^ R) (ind fun x => ∀ l ∈ Λ, τ.s l x = ε l) := fun x =>
  ind_congr (forall₂_congr fun l hl => by rw [per_sign τ (mem_range.1 (hΛ hl))])

theorem sum_ind (τ : Signature) (ε : ℕ → ℤ) (hε : ∀ l, ε l = 1 ∨ ε l = -1) {R : ℕ}
    {Λ : Finset ℕ} (hΛ : Λ ⊆ range R) :
    ∑ x ∈ range (2 ^ R), ind (fun x => ∀ l ∈ Λ, τ.s l x = ε l) x = 2 ^ R * (1 / 2) ^ Λ.card := by
  classical
  have h := sign_count τ ε hε R Λ hΛ
  have h' : (((range (2 ^ R)).filter fun x : ℕ => ∀ l ∈ Λ, τ.s l x = ε l).card : ℝ) *
      2 ^ Λ.card = 2 ^ R := by exact_mod_cast h
  rw [← h', mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one,
    ← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  unfold ind
  by_cases h : ∀ l ∈ Λ, τ.s l x = ε l
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem av_ind (τ : Signature) (ε : ℕ → ℤ) (hε : ∀ l, ε l = 1 ∨ ε l = -1) {R : ℕ}
    {Λ : Finset ℕ} (hΛ : Λ ⊆ range R) :
    av (2 ^ R) (ind fun x => ∀ l ∈ Λ, τ.s l x = ε l) = (1 / 2) ^ Λ.card := by
  rw [av, sum_ind τ ε hε hΛ]; push_cast; field_simp

/-! ### Residues modulo a power of two -/

theorem vr_mod {a R : ℕ} (ha : 0 < a) (h : vr a < R) : 0 < a % 2 ^ R ∧ vr (a % 2 ^ R) = vr a := by
  rw [← vr_eq_iff, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]
  exact vr_eq_iff.2 ⟨ha, rfl⟩

theorem vr_mod' {a R₀ R : ℕ} (ha : 0 < a) (h : R₀ ≤ vr a) (hR : R₀ ≤ R) :
    a % 2 ^ R = 0 ∨ R₀ ≤ vr (a % 2 ^ R) := by
  rcases Nat.eq_zero_or_pos (a % 2 ^ R) with h0 | h0
  · exact Or.inl h0
  · right
    rw [← pow_dvd_iff h0]
    exact (Nat.dvd_mod_iff (pow_dvd_pow 2 hR)).2 ((pow_dvd_iff ha).2 h)

theorem vn_mod {a R Λ : ℕ} (ha : 0 < a) (h : vr a + Λ + 1 ≤ R) :
    (2 : ℤ) ^ Λ ∣ (vn (a % 2 ^ R) : ℤ) - vn a := by
  obtain ⟨h1, h2⟩ := vr_mod ha (show vr a < R by omega)
  have e1 := v_spec ha
  have e2 := v_spec h1
  rw [h2] at e2
  have d : (2 : ℤ) ^ R ∣ ((a % 2 ^ R : ℕ) : ℤ) - a := by
    have := Nat.mod_add_div a (2 ^ R)
    refine ⟨-((a / 2 ^ R : ℕ) : ℤ), ?_⟩
    have h3 : ((a % 2 ^ R : ℕ) : ℤ) + 2 ^ R * ((a / 2 ^ R : ℕ) : ℤ) = a := by exact_mod_cast this
    linarith
  have e3 : ((a % 2 ^ R : ℕ) : ℤ) - a = 2 ^ (vr a + 1) * ((vn (a % 2 ^ R) : ℤ) - vn a) := by
    have e1' : (a : ℤ) = 2 ^ vr a * (2 * vn a + 1) := by exact_mod_cast e1
    have e2' : ((a % 2 ^ R : ℕ) : ℤ) = 2 ^ vr a * (2 * vn (a % 2 ^ R) + 1) := by exact_mod_cast e2
    rw [e2']
    conv_lhs => rw [e1']
    rw [pow_succ]; ring
  rw [e3] at d
  have d' := (pow_dvd_pow (2 : ℤ) (show vr a + 1 + Λ ≤ R by omega)).trans d
  rw [pow_add] at d'
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) d'

/-- The contribution of the prime `2` for `v₂(a) = r`. -/
noncomputable def er (r : ℕ) : ℝ := if r = 0 then 1 else 1 / 2

theorem er_nonneg (r : ℕ) : 0 ≤ er r := by unfold er; split_ifs <;> norm_num

theorem e₂_mul (r n : ℕ) : e₂ (2 ^ r * (2 * n + 1)) = er r := by
  unfold e₂ er
  cases r with
  | zero => rw [if_pos (by omega), if_pos rfl]
  | succ r => rw [if_neg (by rw [pow_succ, mul_assoc, mul_left_comm]; omega), if_neg (by omega)]

/-- The sum over all residues, if `G` is bounded by `B` on the multiples of `2^R₀`. -/
theorem sum_residues {G : ℕ → ℝ} {R₀ R : ℕ} {B : ℝ} (h : R₀ ≤ R) (hB : 0 ≤ B)
    (hG : ∀ m, G (2 ^ R₀ * m) ≤ B) :
    ∑ j ∈ range (2 ^ R), e₂ j * G j ≤
      ∑ r ∈ range R₀, er r * ∑ n ∈ range (2 ^ (R - 1 - r)), G (2 ^ r * (2 * n + 1)) +
        2 ^ R * (1 / 2) ^ R₀ * B := by
  rw [sum_dyadic _ h]
  refine add_le_add (le_of_eq ?_) ?_
  · refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by rw [e₂_mul]
  · have : ∀ m ∈ range (2 ^ (R - R₀)), e₂ (2 ^ R₀ * m) * G (2 ^ R₀ * m) ≤ B := fun m _ =>
      (mul_le_mul_of_nonneg_left (hG m) (e₂_bd _).1).trans (mul_le_of_le_one_left hB (e₂_bd _).2)
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    push_cast
    have : (2 : ℝ) ^ (R₀ + u) * (1 / 2) ^ R₀ = 2 ^ u := by
      rw [pow_add, mul_right_comm, ← mul_pow]; norm_num
    rw [this]

/-- The density of the numbers with `v₂(a) ≡ 0, 1 (mod 2)`, with the factors `er`. -/
theorem sum_er {y0 y1 : ℝ} (h0 : 0 ≤ y0) (h1 : 0 ≤ y1) (n : ℕ) :
    ∑ r ∈ range n, er r * (1 / 2) ^ (r + 1) * (if r % 2 = 0 then y0 else y1) ≤
      7 / 12 * y0 + 1 / 6 * y1 := by
  have key : ∀ m : ℕ, ∑ r ∈ range (2 * (m + 1)),
      er r * (1 / 2) ^ (r + 1) * (if r % 2 = 0 then y0 else y1) =
      7 / 12 * y0 + 1 / 6 * y1 - (1 / 4) ^ (m + 1) * (y0 / 3 + y1 / 6) := by
    intro m
    induction m with
    | zero => norm_num [sum_range_succ, er]; ring
    | succ m ih =>
      rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
      have p1 : (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) = 1 / 2 * (1 / 4) ^ (m + 1) := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have p2 : (1 / 2 : ℝ) ^ (2 * (m + 1) + 1 + 1) = 1 / 4 * (1 / 4) ^ (m + 1) := by
        rw [pow_succ, p1]; ring
      have q1 : er (2 * (m + 1)) = 1 / 2 := if_neg (by omega)
      have q2 : er (2 * (m + 1) + 1) = 1 / 2 := if_neg (by omega)
      have q3 : 2 * (m + 1) % 2 = 0 := by omega
      have q4 : ¬(2 * (m + 1) + 1) % 2 = 0 := by omega
      rw [p1, p2, q1, q2, if_pos q3, if_neg q4, pow_succ (1 / 4 : ℝ) (m + 1)]
      ring
  have h2 : ∑ r ∈ range n, er r * (1 / 2) ^ (r + 1) * (if r % 2 = 0 then y0 else y1) ≤
      ∑ r ∈ range (2 * (n + 1)), er r * (1 / 2) ^ (r + 1) * (if r % 2 = 0 then y0 else y1) := by
    refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun r _ _ => ?_
    have := er_nonneg r
    split_ifs <;> positivity
  rw [key] at h2
  have : 0 ≤ (1 / 4 : ℝ) ^ (n + 1) * (y0 / 3 + y1 / 6) := by positivity
  linarith

theorem small_half {B δ : ℝ} (hδ : 0 < δ) : ∃ R₀ : ℕ, (1 / 2 : ℝ) ^ R₀ * B ≤ δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (|B| + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hn
  have h1 := le_abs_self B
  have h2 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  nlinarith

end Lax219221Proofs
