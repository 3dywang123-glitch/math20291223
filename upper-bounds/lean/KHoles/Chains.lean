import KHoles.Open
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-!
# Upper and lower chains (Section 4, "One-line holes")
-/

namespace KHoles

open Polynomial Finset

variable (K : Kind) (τ : Signature)

theorem above_of_lead {i k j : ℤ} (h : 0 < D (lead K τ) i k j) : Above K τ i k j :=
  ⟨0, by simp, h⟩

theorem below_of_lead {i k j : ℤ} (h : D (lead K τ) i k j < 0) : Below K τ i k j :=
  ⟨0, by simp, by simpa using h⟩

theorem lead_nonneg_of_above {i k j : ℤ} (h : Above K τ i k j) : 0 ≤ D (lead K τ) i k j := by
  by_contra h'
  exact h.asymm (below_of_lead K τ (not_le.1 h'))

/-- An upper chain over `0 t`, given by the set `S` of its interior vertices: they lie above
`0 t`, and every number above `0 t` lies above every pair of elements of `S ∪ {0, t}` which
encloses it. -/
def UpperChain (t : ℤ) (S : Finset ℤ) : Prop :=
  (∀ k ∈ S, 0 < k ∧ k < t ∧ Above K τ 0 k t) ∧
  ∀ k, 0 < k → k < t → Above K τ 0 k t →
    ∀ p ∈ insert 0 (insert t S), ∀ q ∈ insert 0 (insert t S), p < k → k < q → Above K τ p k q

variable {K τ} in
theorem UpperChain.subset {t : ℤ} {S T : Finset ℤ} (h : UpperChain K τ t T) (hS : S ⊆ T) :
    UpperChain K τ t S :=
  ⟨fun k hk => h.1 k (hS hk), fun k h1 h2 h3 p hp q hq =>
    h.2 k h1 h2 h3 p (insert_subset_insert _ (insert_subset_insert _ hS) hp) q
      (insert_subset_insert _ (insert_subset_insert _ hS) hq)⟩

open Classical in
/-- The family of all upper chains. -/
noncomputable def upChains (t : ℤ) : Finset (Finset ℤ) :=
  (Ioo 0 t).powerset.filter (UpperChain K τ t)

theorem mem_upChains {t : ℤ} {S : Finset ℤ} : S ∈ upChains K τ t ↔ UpperChain K τ t S := by
  classical
  rw [upChains, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h k hk => mem_Ioo.2 ⟨(h.1 k hk).1, (h.1 k hk).2.1⟩

/-- `U_t(q)`: the sum of `q^j` over all upper chains, `j` being the number of interior
vertices. -/
noncomputable def U (t : ℤ) : ℚ[X] := ∑ S ∈ upChains K τ t, X ^ S.card

/-- `L_t(q)`: the same for lower chains, which are the upper chains of `-f`. -/
noncomputable def L (t : ℤ) : ℚ[X] := U K τ.neg t

theorem L_neg (t : ℤ) : L K τ.neg t = U K τ t := by rw [L, Signature.neg_neg']

theorem UL_neg (t : ℤ) : U K τ.neg t * L K τ.neg t = U K τ t * L K τ t := by
  rw [L_neg, mul_comm]; rfl

/-- The sets of the form `f(S)`, for an injective `f`, contribute the same polynomial. -/
theorem sum_image_family {f : ℤ → ℤ} (hf : Function.Injective f) (A : Finset (Finset ℤ)) :
    ∑ S ∈ A.image (Finset.image f), (X : ℚ[X]) ^ S.card = ∑ S ∈ A, X ^ S.card := by
  rw [sum_image (fun S _ T _ h => image_injective hf h)]
  exact sum_congr rfl fun S _ => by rw [card_image_of_injective _ hf]

theorem upperChain_refl {t : ℤ} {S : Finset ℤ} (h : UpperChain K τ t S) :
    UpperChain K (τ.refl t) t (S.image fun i => t - i) := by
  have hm : ∀ p ∈ insert 0 (insert t (S.image fun i => t - i)), t - p ∈ insert 0 (insert t S) := by
    intro p hp
    simp only [mem_insert, mem_image] at hp ⊢
    rcases hp with rfl | rfl | ⟨a, ha, rfl⟩
    · simp
    · simp
    · simp [ha]
  refine ⟨fun k hk => ?_, fun k h1 h2 h3 p hp q hq h4 h5 => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
    obtain ⟨h1, h2, h3⟩ := h.1 a ha
    refine ⟨by omega, by omega, ?_⟩
    rw [above_refl]; simpa using h3
  · rw [above_refl] at h3 ⊢
    exact h.2 _ (by omega) (by omega) (by simpa using h3) _ (hm q hq) _ (hm p hp) (by omega)
      (by omega)

theorem refl_refl (t : ℤ) : (τ.refl t).refl t = τ := by ext l i; simp

theorem U_refl (t : ℤ) : U K (τ.refl t) t = U K τ t := by
  have hf : Function.Injective fun i : ℤ => t - i := fun a b h => by simpa using h
  have hi : ∀ S : Finset ℤ, (S.image fun i => t - i).image (fun i => t - i) = S := fun S => by
    rw [image_image]; ext x; simp
  rw [U, U, ← sum_image_family hf (upChains K τ t)]
  congr 1
  ext S
  rw [mem_upChains, mem_image]
  constructor
  · intro h
    refine ⟨S.image fun i => t - i, ?_, hi S⟩
    have := upperChain_refl K _ h
    rw [refl_refl] at this
    exact (mem_upChains K τ).2 this
  · rintro ⟨T, hT, rfl⟩
    exact upperChain_refl K τ ((mem_upChains K τ).1 hT)

theorem L_refl (t : ℤ) : L K (τ.refl t) t = L K τ t := U_refl K τ.neg t

/-- If the largest upper chain `Z` contains every upper chain, then `U = (1 + q)^|Z|`. -/
theorem U_eq_pow {t : ℤ} {Z : Finset ℤ} (hZ : UpperChain K τ t Z)
    (h : ∀ z, UpperChain K τ t {z} → z ∈ Z) : U K τ t = (1 + X) ^ Z.card := by
  have : upChains K τ t = Z.powerset := by
    ext S
    rw [mem_upChains, mem_powerset]
    exact ⟨fun hS z hz => h z (hS.subset (by simpa using hz)), fun hS => hZ.subset hS⟩
  rw [U, this, add_comm, ← prod_const, prod_add_one]
  exact sum_congr rfl fun S _ => by rw [prod_const]

end KHoles
