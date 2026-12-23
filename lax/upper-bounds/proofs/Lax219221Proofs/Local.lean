import Lax219221.Constants
import Lax219221.OneLineHoles
import Lax219221.Position
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.Final
import Lax219221Proofs.Period
import Lax219221Proofs.Line
import Lax219221Proofs.NoLarge

/-!
# The one-line averages are uniform

The number of holes with the end points `0`, `t` on a lattice line depends only on finitely many
levels of the signature. Hence it is a periodic function of the line, and the averages of
`Mean.lean` are attained exactly on every full period, for every signature.
-/

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (p c)
open Finset Polynomial

/-- The two signatures agree on the levels below `R`. -/
def EqS (R : ℕ) (σ σ' : Signature) : Prop := ∀ l < R, ∀ i, σ.s l i = σ'.s l i

variable {σ σ' : Signature} {R : ℕ}

theorem EqS.symm (h : EqS R σ σ') : EqS R σ' σ := fun l hl i => (h l hl i).symm

theorem EqS.neg (h : EqS R σ σ') : EqS R σ.neg σ'.neg := fun l hl i => by
  simp only [Signature.neg_s, h l hl i]

theorem coeff_zero_congr (h : EqS (R + 2) σ σ') (K : Kind) (i : ℤ) :
    Lax219221.Signatures.coeff σ K 0 i = Lax219221.Signatures.coeff σ' K 0 i := by
  have h0 := h 0 (by omega) i
  have h1 := h 1 (by omega) i
  cases K <;> simp [Lax219221.Signatures.coeff, h0, h1]

theorem above_congr (K : Kind) {i k j : ℤ} (h1 : i < k) (h2 : k < j) (hj : j - i ≤ 2 ^ R)
    (h : EqS (R + 1) σ σ') : Above K σ i k j ↔ Above K σ' i k j := by
  induction R generalizing K σ σ' i k j with
  | zero => norm_num at hj; omega
  | succ R ih =>
    by_cases hp : (k - i) % 2 = 0 ∧ (j - k) % 2 = 0
    · obtain ⟨k', rfl⟩ : ∃ k', k = i + 2 * k' := ⟨(k - i) / 2, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = i + 2 * j' := ⟨(j - i) / 2, by omega⟩
      have e : i = i + 2 * 0 := by ring
      rw [pow_succ] at hj
      have := ih K.next (σ := σ.half i) (σ' := σ'.half i) (i := 0) (k := k') (j := j')
        (by omega) (by omega) (by omega) fun l hl m => h (l + 1) (by omega) _
      rw [← above_half, ← above_half, ← e] at this
      exact this
    · rw [above_lead K σ h1 h2 hp, above_lead K σ' h1 h2 hp]
      simp only [D, coeff_zero_congr h]

theorem upperChain_congr (K : Kind) (h : EqS (R + 1) σ σ') {t : ℤ} (ht : t ≤ 2 ^ R)
    {S : Finset ℤ} (hS : UpperChain K σ t S) : UpperChain K σ' t S := by
  have key : ∀ {i k j : ℤ}, 0 ≤ i → i < k → k < j → j ≤ t →
      (Above K σ i k j ↔ Above K σ' i k j) := fun a b c d => above_congr K b c (by omega) h
  obtain ⟨h1, h2⟩ := hS
  have hm : ∀ p ∈ insert 0 (insert t S), 0 < t → 0 ≤ p ∧ p ≤ t := by
    intro p hp h0
    simp only [mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact ⟨le_rfl, h0.le⟩
    · exact ⟨h0.le, le_rfl⟩
    · have := h1 p hp; exact ⟨this.1.le, this.2.1.le⟩
  refine ⟨fun k hk => ?_, fun k a b c p hp q hq d e => ?_⟩
  · obtain ⟨a, b, c⟩ := h1 k hk
    exact ⟨a, b, (key le_rfl a b le_rfl).1 c⟩
  · have hp' := hm p hp (by omega)
    have hq' := hm q hq (by omega)
    exact (key hp'.1 d e hq'.2).1 (h2 k a b ((key le_rfl a b le_rfl).2 c) p hp q hq d e)

theorem U_congr (K : Kind) (h : EqS (R + 1) σ σ') {t : ℤ} (ht : t ≤ 2 ^ R) :
    U K σ t = U K σ' t := by
  classical
  unfold U upChains
  congr 1
  exact filter_congr fun S _ => ⟨upperChain_congr K h ht, upperChain_congr K h.symm ht⟩

/-- `P` depends only on the levels `≤ R` if `t ≤ 2^R`. -/
theorem P_congr (K : Kind) (h : EqS (R + 1) σ σ') {t : ℤ} (ht : t ≤ 2 ^ R) :
    P K σ t = P K σ' t := by
  rw [P, P, L, L, U_congr K h ht, U_congr K h.neg ht]

/-- The number of holes with `j + 2` points and the end points `0`, `t` on the line through the
points `x + i a`, where `a = 2^r (2 n + 1)`. -/
noncomputable def pr (τ : Signature) (t j r : ℕ) (n x : ℤ) : ℝ :=
  (((P (Kind.next^[r] .F) (τ.restrict x r n) t).coeff j : ℚ) : ℝ)

theorem pr_nonneg (τ : Signature) (t j r : ℕ) (n x : ℤ) : 0 ≤ pr τ t j r n x := by
  unfold pr; exact_mod_cast P_coeff_nonneg _ _ _ _

theorem pr_zero (τ : Signature) {t j : ℕ} (ht : 2 ≤ t) (hj : 5 ≤ j) (r : ℕ) (n x : ℤ) :
    pr τ t j r n x = 0 := by
  unfold pr; rw [P_coeff_zero _ _ ht hj]; simp

variable {Λ : ℕ}

theorem pr_congr (τ : Signature) {t : ℕ} (ht : t ≤ 2 ^ Λ) (j r : ℕ) {n n' x x' : ℤ}
    (hx : (2 : ℤ) ^ (r + Λ + 1) ∣ x' - x) (hn : (2 : ℤ) ^ Λ ∣ n' - n) :
    pr τ t j r n x = pr τ t j r n' x' := by
  have h : EqS (Λ + 1) (τ.restrict x r n) (τ.restrict x' r n') := by
    intro l hl i
    simp only [Signature.restrict]
    refine (τ.s_eq (Int.emod_eq_zero_of_dvd ?_)).symm
    have e : x' + i * (2 ^ r * (2 * n' + 1)) - (x + i * (2 ^ r * (2 * n + 1))) =
        (x' - x) + i * (2 ^ (r + 1) * (n' - n)) := by rw [pow_succ]; ring
    rw [e]
    refine dvd_add ((pow_dvd_pow 2 (by omega)).trans hx) (Dvd.dvd.mul_left ?_ _)
    refine (pow_dvd_pow 2 (show r + l + 1 ≤ r + 1 + Λ by omega)).trans ?_
    rw [pow_add]; exact mul_dvd_mul_left _ hn
  unfold pr
  rw [P_congr _ h (by exact_mod_cast ht)]

theorem per_x (τ : Signature) {t : ℕ} (ht : t ≤ 2 ^ Λ) (j r : ℕ) (n : ℤ) {R : ℕ}
    (hR : r + Λ + 1 ≤ R) : Per (2 ^ R) (fun x => pr τ t j r n x) := fun x =>
  (pr_congr τ ht j r (by push_cast; simpa using pow_dvd_pow 2 hR) (by simp)).symm

theorem per_n (τ : Signature) {t : ℕ} (ht : t ≤ 2 ^ Λ) (j r : ℕ) (x : ℤ) {S : ℕ} (hS : Λ ≤ S) :
    Per (2 ^ S) (fun n => pr τ t j r n x) := fun n =>
  (pr_congr τ ht j r (by simp) (by push_cast; simpa using pow_dvd_pow 2 hS)).symm

/-- The type of the function on a line with `v₂(a) = r`. -/
def Kd (r : ℕ) : Kind := if r % 2 = 0 then .F else .G

/-- The average over a full period. -/
theorem mean_pr (τ : Signature) {t : ℕ} (ht : 0 < t) (hΛ : t ≤ 2 ^ Λ) (j r : ℕ) {R S : ℕ}
    (hR : r + Λ + 1 ≤ R) (hS : Λ ≤ S) :
    ∑ x ∈ range (2 ^ R), ∑ n ∈ range (2 ^ S), pr τ t j r n x = 2 ^ R * 2 ^ S * cf (Kd r) j t := by
  choose N hN using fun c : ℕ => line_average τ r c ht
  obtain ⟨M, hM⟩ : ∃ M, ∀ c < 2 ^ r, N c ≤ M :=
    ⟨(range (2 ^ r)).sup N, fun c hc => le_sup (f := N) (mem_range.2 hc)⟩
  -- a larger period
  obtain ⟨u, hu⟩ : ∃ u, r + (M + R) = R + u := ⟨r + M, by omega⟩
  have big : ∑ x ∈ range (2 ^ (R + u)), ∑ n ∈ range (2 ^ (S + M)), pr τ t j r n x =
      2 ^ (R + u) * 2 ^ (S + M) * cf (Kd r) j t := by
    rw [← hu, pow_add, sum_range_mul' (fun x : ℕ => ∑ n ∈ range (2 ^ (S + M)), pr τ t j r n x),
      sum_comm]
    have : ∀ c ∈ range (2 ^ r), ∑ y ∈ range (2 ^ (M + R)), ∑ n ∈ range (2 ^ (S + M)),
        pr τ t j r n ((2 ^ r * y + c : ℕ) : ℤ) = 2 ^ (M + R) * 2 ^ (S + M) * cf (Kd r) j t := by
      intro c hc
      have h := hN c (M + R) (by have := hM c (mem_range.1 hc); omega) (S + M)
        (by have := hM c (mem_range.1 hc); omega)
      have h' := congrArg (fun q : ℚ[X] => ((q.coeff j : ℚ) : ℝ)) h
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at h'
      push_cast at h'
      rw [cf, Kd, ← h']
      refine sum_congr rfl fun y _ => sum_congr rfl fun n _ => ?_
      unfold pr
      rw [show ((2 ^ r * y + c : ℕ) : ℤ) = (c : ℤ) + 2 ^ r * y by push_cast; ring]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  -- reduction
  have red : ∑ x ∈ range (2 ^ (R + u)), ∑ n ∈ range (2 ^ (S + M)), pr τ t j r n x =
      2 ^ u * (2 ^ M * ∑ x ∈ range (2 ^ R), ∑ n ∈ range (2 ^ S), pr τ t j r n x) := by
    have e1 : ∀ x : ℤ, ∑ n ∈ range (2 ^ (S + M)), pr τ t j r n x =
        2 ^ M * ∑ n ∈ range (2 ^ S), pr τ t j r n x := fun x => by
      have := (per_n τ hΛ j r x hS).sum_mul 0 (2 ^ M)
      rw [pow_add]; simpa using this
    simp only [e1, ← mul_sum]
    rw [sum_comm, sum_comm (s := range (2 ^ R))]
    have e2 : ∀ n : ℤ, ∑ x ∈ range (2 ^ (R + u)), pr τ t j r n x =
        2 ^ u * ∑ x ∈ range (2 ^ R), pr τ t j r n x := fun n => by
      have := (per_x τ hΛ j r n hR).sum_mul 0 (2 ^ u)
      rw [pow_add]; simpa using this
    simp only [e2, ← mul_sum]; ring
  rw [red, pow_add, pow_add] at big
  have h1 : (2 : ℝ) ^ u ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ u * 2 ^ M * (∑ x ∈ range (2 ^ R), ∑ n ∈ range (2 ^ S), pr τ t j r n x) =
      2 ^ u * 2 ^ M * (2 ^ R * 2 ^ S * cf (Kd r) j t) := by linarith
  exact mul_left_cancel₀ (mul_ne_zero h1 h2) h3

end Lax219221Proofs
