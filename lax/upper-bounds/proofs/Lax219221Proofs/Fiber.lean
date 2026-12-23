import Lax219221.Constants
import Lax219221.HoleNumbers
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.LimLine
import Lax219221Proofs.Normal

/-!
# Two-line holes with a given direction

For a fixed first coordinate `a` of the direction, the sum over the first coordinates `a'` of the
vectors between the two lines is computed. The signs, the parity condition and the odd primes are
independent.
-/

namespace Lax219221Proofs

open Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (p c)
open Lax219221.HoleNumbers (h)
open Lax219221.PowersOfTwo (B)
open Finset

instance (τ : Signature) (c c' r : ℕ) (x x' : ℤ) : Decidable (Q2 τ c c' r x x') := by
  unfold Q2; infer_instance

/-- The proportion of the positions `x` with the right signs. -/
noncomputable def rho (τ : Signature) (c c' r R : ℕ) (a' : ℤ) : ℝ :=
  av (2 ^ R) (ind fun x => Q2 τ c c' r x (x + a'))

open Classical in
/-- If `a` is even, then `a'` is odd. -/
noncomputable def par (r : ℕ) (a' : ℤ) : ℝ := if r ≠ 0 ∧ a' % 2 = 0 then 0 else 1

theorem par_bd (r : ℕ) (a' : ℤ) : 0 ≤ par r a' ∧ par r a' ≤ 1 := by
  unfold par; split_ifs <;> norm_num

theorem rho_nonneg (τ : Signature) (c c' r R : ℕ) (a' : ℤ) : 0 ≤ rho τ c c' r R a' :=
  av_nonneg (ind_nonneg _)

theorem conv {M : ℕ} {A B : ℤ → ℝ} (hB : Per M B) :
    ∑ a' ∈ range M, ∑ x ∈ range M, A x * B (x + a') =
      (∑ x ∈ range M, A x) * ∑ y ∈ range M, B y := by
  rw [sum_comm, sum_mul]
  exact sum_congr rfl fun x _ => by rw [← mul_sum, hB.sum_shift]

/-- The levels which occur in the condition `Q2`. -/
noncomputable def Lv (r m : ℕ) : Finset ℕ := (range m).image fun l => r + l

theorem card_Lv (r m : ℕ) : (Lv r m).card = m := by
  rw [Lv, card_image_of_injective _ (add_right_injective r), card_range]

theorem Lv_sub {r m R : ℕ} (h : r + m ≤ R) : Lv r m ⊆ range R := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hl
  have := mem_range.1 hk
  rw [mem_range]; omega

theorem mem_Lv {r m : ℕ} {P : ℕ → Prop} : (∀ l ∈ Lv r m, P l) ↔ ∀ l < m, P (r + l) := by
  simp [Lv]

/-- One of the two sign conditions. -/
noncomputable def sg (τ : Signature) (r m : ℕ) (s : ℤ) : ℤ → ℝ :=
  ind fun x => ∀ l ∈ Lv r m, τ.s l x = s

theorem ind_pos {A : ℤ → Prop} {x : ℤ} (h : A x) : ind A x = 1 := by unfold ind; exact if_pos h

theorem ind_neg {A : ℤ → Prop} {x : ℤ} (h : ¬A x) : ind A x = 0 := by unfold ind; exact if_neg h

theorem ind_Q2 (τ : Signature) (c c' r : ℕ) (x x' : ℤ) :
    ind (fun x => Q2 τ c c' r x (x + x')) x =
      sg τ r (c - 1) 1 x * sg τ r (c' - 1) (-1) (x + x') := by
  unfold sg
  by_cases h1 : ∀ l ∈ Lv r (c - 1), τ.s l x = 1
  · by_cases h2 : ∀ l ∈ Lv r (c' - 1), τ.s l (x + x') = -1
    · rw [ind_pos (A := fun x => Q2 τ c c' r x (x + x')) ⟨mem_Lv.1 h1, mem_Lv.1 h2⟩, ind_pos h1,
        ind_pos h2, one_mul]
    · rw [ind_neg (A := fun x => Q2 τ c c' r x (x + x')) fun h => h2 (mem_Lv.2 h.2),
        ind_neg (A := fun x => ∀ l ∈ Lv r (c' - 1), τ.s l x = -1) (x := x + x') h2, mul_zero]
  · rw [ind_neg (A := fun x => Q2 τ c c' r x (x + x')) fun h => h1 (mem_Lv.2 h.1), ind_neg h1,
      zero_mul]

theorem per_sg (τ : Signature) {r m R : ℕ} (h : r + m ≤ R) (s : ℤ) : Per (2 ^ R) (sg τ r m s) :=
  per_ind τ (fun _ => s) (Lv_sub h)

theorem sum_sg (τ : Signature) {r m R : ℕ} (h : r + m ≤ R) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∑ x ∈ range (2 ^ R), sg τ r m s x = 2 ^ R * (1 / 2) ^ m := by
  have := sum_ind τ (fun _ => s) (fun _ => hs) (Lv_sub h)
  rwa [card_Lv] at this

theorem per_s0 (τ : Signature) {R : ℕ} (hR : 0 < R) : Per (2 ^ R) fun x => (τ.s 0 x : ℝ) :=
  fun x => by simp only [per_sign τ hR]

/-- The sign `u` on the level `0` and the sign `s` on the levels in `Lv r m`. -/
def Au (τ : Signature) (r m : ℕ) (s u : ℤ) (x : ℤ) : Prop :=
  ∀ l ∈ insert 0 (Lv r m), τ.s l x = if l = 0 then u else s

/-- The sign of the level `0` is independent of the higher levels. -/
theorem sum_sg_s0 (τ : Signature) {r m R : ℕ} (hr : r ≠ 0) (h : r + m ≤ R) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : ∑ x ∈ range (2 ^ R), sg τ r m s x * (τ.s 0 x : ℝ) = 0 := by
  have h0 : 0 ∉ Lv r m := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h; omega
  have sub : insert 0 (Lv r m) ⊆ range R := by
    intro l hl
    rcases mem_insert.1 hl with rfl | hl
    · rw [mem_range]; omega
    · exact Lv_sub h hl
  have key : ∀ u : ℤ, (u = 1 ∨ u = -1) → ∑ x ∈ range (2 ^ R), ind (Au τ r m s u) x =
      2 ^ R * (1 / 2) ^ (m + 1) := fun u hu => by
    have := sum_ind τ (fun l => if l = 0 then u else s) (fun l => by split_ifs <;> assumption) sub
    rwa [card_insert_of_notMem h0, card_Lv] at this
  have e : ∀ x : ℤ, sg τ r m s x * (τ.s 0 x : ℝ) =
      ind (Au τ r m s 1) x - ind (Au τ r m s (-1)) x := by
    intro x
    have e1 : ∀ u : ℤ, Au τ r m s u x ↔ τ.s 0 x = u ∧ ∀ l ∈ Lv r m, τ.s l x = s := fun u => by
      unfold Au
      rw [forall_mem_insert, if_pos rfl]
      refine and_congr_right fun _ => forall₂_congr fun l hl => ?_
      have hl0 : l ≠ 0 := by rintro rfl; exact h0 hl
      rw [if_neg hl0]
    unfold sg
    by_cases h1 : ∀ l ∈ Lv r m, τ.s l x = s
    · rcases τ.sign 0 x with h2 | h2
      · have n : ¬Au τ r m s (-1) x := fun h => by
          have := ((e1 (-1)).1 h).1; rw [h2] at this; norm_num at this
        rw [ind_pos h1, ind_pos ((e1 1).2 ⟨h2, h1⟩), ind_neg n, h2]
        norm_num
      · have n : ¬Au τ r m s 1 x := fun h => by
          have := ((e1 1).1 h).1; rw [h2] at this; norm_num at this
        rw [ind_pos h1, ind_neg n, ind_pos ((e1 (-1)).2 ⟨h2, h1⟩), h2]
        norm_num
    · have n1 : ¬Au τ r m s 1 x := fun h => h1 ((e1 1).1 h).2
      have n2 : ¬Au τ r m s (-1) x := fun h => h1 ((e1 (-1)).1 h).2
      rw [ind_neg h1, ind_neg n1, ind_neg n2]
      norm_num
  simp only [e, sum_sub_distrib]
  rw [key 1 (Or.inl rfl), key (-1) (Or.inr rfl), sub_self]

theorem par_eq (τ : Signature) {r : ℕ} (hr : r ≠ 0) (x a' : ℤ) :
    par r a' = 1 / 2 * (1 - (τ.s 0 x : ℝ) * (τ.s 0 (x + a') : ℝ)) := by
  unfold par
  rcases Int.emod_two_eq_zero_or_one a' with h | h
  · rw [if_pos ⟨hr, h⟩, τ.s0_eq (show (x + a' - x) % 2 = 0 by omega)]
    rcases τ.sign 0 x with h | h <;> rw [h] <;> norm_num
  · rw [if_neg (by omega), τ.s0_neg (show (x + a' - x) % 2 = 1 by omega)]
    rcases τ.sign 0 x with h | h <;> rw [h] <;> norm_num

/-- The average over `a'` and `x`. -/
theorem av_rho (τ : Signature) (c c' : ℕ) {r R : ℕ} (h1 : r + (c - 1) ≤ R) (h2 : r + (c' - 1) ≤ R) :
    av (2 ^ R) (fun a' => rho τ c c' r R a' * par r a') =
      er r * ((1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1)) := by
  have pB := per_sg τ h2 (-1)
  have s1 := sum_sg τ h1 (Or.inl (rfl : (1 : ℤ) = 1))
  have s2 := sum_sg τ h2 (Or.inr (rfl : (-1 : ℤ) = -1))
  have base := conv (A := sg τ r (c - 1) 1) pB
  rw [s1, s2] at base
  have pos : (0 : ℝ) < 2 ^ R := by positivity
  have e0 : ∑ a' ∈ range (2 ^ R), rho τ c c' r R a' * par r a' =
      (∑ a' ∈ range (2 ^ R), ∑ x ∈ range (2 ^ R),
        sg τ r (c - 1) 1 x * sg τ r (c' - 1) (-1) (x + a') * par r a') / 2 ^ R := by
    rw [sum_div]
    refine sum_congr rfl fun a' _ => ?_
    rw [rho, av, ← sum_mul]
    simp only [ind_Q2]
    push_cast; ring
  rw [av, e0]
  by_cases hr : r = 0
  · have : ∀ a' : ℤ, par r a' = 1 := fun a' => by unfold par; rw [if_neg (by omega)]
    simp only [this, mul_one]
    rw [base, er, if_pos hr]
    push_cast; field_simp
  · have hR : 0 < R := by omega
    have pB' := pB.mul (per_s0 τ hR)
    have b2 := conv (A := fun x => sg τ r (c - 1) 1 x * (τ.s 0 x : ℝ)) pB'
    rw [sum_sg_s0 τ hr h1 (Or.inl rfl), zero_mul] at b2
    have e1 : ∀ a' x : ℤ, sg τ r (c - 1) 1 x * sg τ r (c' - 1) (-1) (x + a') * par r a' =
        1 / 2 * (sg τ r (c - 1) 1 x * sg τ r (c' - 1) (-1) (x + a')) -
          1 / 2 * (sg τ r (c - 1) 1 x * (τ.s 0 x : ℝ) *
            (sg τ r (c' - 1) (-1) (x + a') * (τ.s 0 (x + a') : ℝ))) := fun a' x => by
      rw [par_eq τ hr x a']; ring
    simp only [e1, sum_sub_distrib, ← mul_sum]
    rw [base, b2, er, if_neg hr]
    push_cast; field_simp; ring

/-! ### The coprimality -/

theorem per_rho (τ : Signature) (c c' : ℕ) {r R : ℕ} (hR : 0 < R) (h2 : r + (c' - 1) ≤ R) :
    Per (2 ^ R) fun a' => rho τ c c' r R a' * par r a' := by
  have p1 : Per (2 ^ R) (rho τ c c' r R) := fun a' => by
    unfold rho av
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [ind_Q2, ind_Q2, ← add_assoc, per_sg τ h2 (-1) (x + a')]
  have p2 : Per (2 ^ R) (par r) := fun a' => by
    have : (a' + ((2 ^ R : ℕ) : ℤ)) % 2 = a' % 2 := by
      obtain ⟨u, rfl⟩ : ∃ u, R = u + 1 := ⟨R - 1, by omega⟩
      push_cast; rw [pow_succ]; omega
    unfold par; rw [this]
  exact p1.mul p2

/-- The density for the residue `i` of `a`; the factor `2` takes care of `e₂`. -/
noncomputable def G2 (c c' R₀ i : ℕ) : ℝ :=
  if i = 0 ∨ R₀ ≤ vr i then 2 else (1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1)

theorem G2_nonneg (c c' R₀ i : ℕ) : 0 ≤ G2 c c' R₀ i := by unfold G2; split_ifs <;> positivity

/-- The proportion of the positions, for the direction `a` and the vector `a'`. -/
noncomputable def Fr (τ : Signature) (c c' R₀ R a : ℕ) (a' : ℤ) : ℝ :=
  if R₀ ≤ vr a then 1 else rho τ c c' (vr a) R a'

theorem e₂_eq {a : ℕ} (ha : 0 < a) : e₂ a = er (vr a) := by
  conv_lhs => rw [v_spec ha]
  exact e₂_mul _ _

/-- The sum over the vectors `a'` in an interval which are prime to `a`. -/
theorem fiber_sum (τ : Signature) (c c' z : ℕ) {R₀ R a : ℕ} (hR0 : R₀ < R) (h1 : R₀ + (c - 1) ≤ R)
    (h2 : R₀ + (c' - 1) ≤ R) (ha : 0 < a) {T : Finset ℤ} {u v : ℤ} {n : ℝ} (hT : T ⊆ Ico u v)
    (hn : (v : ℝ) - u ≤ n) (hn0 : 0 ≤ n) (hg : ∀ a' ∈ T, Int.gcd a a' = 1) :
    ∑ a' ∈ T, Fr τ c c' R₀ R a a' ≤ (n + (2 ^ R * ∏ q ∈ Qs z, q : ℕ)) *
      (e₂ a * G2 c c' R₀ (a % 2 ^ R) * sv (Qs z) (fun q => 1 / q) a) := by
  have hp : ∀ q ∈ Qs z, q.Prime := fun q hq => Qs_prime hq
  -- the sieve in the variable `a'`
  let k : ℕ → ℝ := fun q => if q ∣ a then 1 else 0
  have sv1 : ∀ a' ∈ T, sv (Qs z) k a' = 1 := by
    intro a' ha'
    refine prod_eq_one fun q hq => ?_
    by_cases h : (q : ℤ) ∣ a'
    · have : ¬q ∣ a := fun h' => by
        have := Int.dvd_coe_gcd (Int.natCast_dvd_natCast.2 h') h
        rw [hg a' ha'] at this
        exact (hp q hq).one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast this))
      simp [k, this]
    · simp [h]
  have k1 : ∀ q ∈ Qs z, k q ≤ 1 := fun q _ => by simp only [k]; split_ifs <;> norm_num
  have prodk : ∏ q ∈ Qs z, (1 - k q / q) = sv (Qs z) (fun q => 1 / q) a := by
    unfold sv
    refine prod_congr rfl fun q _ => ?_
    by_cases h : q ∣ a
    · simp only [k]; rw [if_pos h, if_pos (by exact_mod_cast h)]
    · simp only [k]; rw [if_neg h, if_neg (by exact_mod_cast h)]; simp
  have gen : ∀ {f : ℤ → ℝ}, Per (2 ^ R) f → (∀ x, 0 ≤ f x) → (∀ a' ∈ T, Fr τ c c' R₀ R a a' ≤ f a') →
      ∑ a' ∈ T, Fr τ c c' R₀ R a a' ≤ (n + (2 ^ R * ∏ q ∈ Qs z, q : ℕ)) *
        (av (2 ^ R) f * sv (Qs z) (fun q => 1 / q) a) := by
    intro f pf f0 hf
    obtain ⟨per, hav⟩ := pf.sieve (by positivity) k (Qs z) hp fun q hq => Qs_coprime hq R
    have := per.sum_le' (Nat.mul_pos (by positivity) (prod_pos fun q hq => (hp q hq).pos))
      (fun x => mul_nonneg (f0 x) (sv_nonneg k1 x)) hT hn hn0
    rw [hav, prodk] at this
    refine (sum_le_sum fun a' ha' => ?_).trans this
    rw [sv1 a' ha', mul_one]; exact hf a' ha'
  have sv0 : 0 ≤ sv (Qs z) (fun q => 1 / (q : ℝ)) a := sv_nonneg (fun q hq =>
    div_le_one_of_le₀ (by exact_mod_cast (hp q hq).one_lt.le) (by positivity)) _
  have hM : (0 : ℝ) ≤ n + (2 ^ R * ∏ q ∈ Qs z, q : ℕ) := by positivity
  by_cases hr : R₀ ≤ vr a
  · have e1 : G2 c c' R₀ (a % 2 ^ R) = 2 := if_pos (vr_mod' ha hr hR0.le)
    refine (gen (f := fun _ => 1) (fun x => rfl) (fun _ => zero_le_one) fun a' _ => ?_).trans ?_
    · rw [Fr, if_pos hr]
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ sv0) hM
      have : av (2 ^ R) (fun _ => (1 : ℝ)) = 1 := by
        rw [av, sum_const, card_range, nsmul_eq_mul, mul_one, div_self (by positivity)]
      rw [this, e1]
      unfold e₂; split_ifs <;> norm_num
  · obtain ⟨g1, g2⟩ := vr_mod ha (show vr a < R by omega)
    have e1 : G2 c c' R₀ (a % 2 ^ R) = (1 / 2) ^ (c - 1) * (1 / 2) ^ (c' - 1) :=
      if_neg (by rw [g2]; omega)
    refine (gen (per_rho τ c c' (r := vr a) (by omega) (by omega))
      (fun x => mul_nonneg (rho_nonneg _ _ _ _ _ _) (par_bd _ _).1) fun a' ha' => ?_).trans ?_
    · rw [Fr, if_neg hr]
      have : par (vr a) a' = 1 := by
        unfold par
        refine if_neg fun ⟨p, q⟩ => ?_
        have e : a % 2 = 0 := by
          by_contra h; exact p (vr_odd (by omega))
        have h3 := Int.dvd_coe_gcd (show (2 : ℤ) ∣ (a : ℤ) by omega) (show (2 : ℤ) ∣ a' by omega)
        rw [hg a' ha'] at h3; norm_num at h3
      rw [this, mul_one]
    · rw [av_rho τ c c' (by omega) (by omega), e1, e₂_eq ha]

end Lax219221Proofs
