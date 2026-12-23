import Lax219221.OneLineHoles
import Lax219221.Position
import Lax219221.Signatures
import Lax219221Proofs.Chains

/-!
# Proposition 12: odd `t`, type `F`, chains with at most two interior vertices

`l` and `h` are the values of the leading term at `0` and `t`. The leading term has the
values `l`, `-4-l`, `h`, `4-h` on the residue classes of `0`, `2`, `t`, `t+2` modulo `4`.
-/

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
open Polynomial Finset

variable (τ : Signature)

/-- The values of the leading term `2τ₀ + τ₁`. -/
def Heights (t l h : ℤ) : Prop :=
  ∀ k, (k % 4 = 0 → lead .F τ k = l) ∧ (k % 4 = 2 → lead .F τ k = -4 - l) ∧
    ((k - t) % 4 = 0 → lead .F τ k = h) ∧ ((k - t) % 4 = 2 → lead .F τ k = 4 - h)

theorem heights_of {t l h : ℤ} (ht : t % 2 = 1) (h0 : τ.s 0 0 = -1) (hl : lead .F τ 0 = l)
    (hh : lead .F τ t = h) : Heights τ t l h := by
  have h1 : τ.s 0 t = 1 := by rw [τ.s0_neg (i := 0) (by omega), h0]; rfl
  refine fun k => ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [← hl]; exact lead_four .F τ (by omega)
  · rw [leadF_two τ (i := 0) (by omega), h0, hl]; ring
  · rw [← hh]; exact lead_four .F τ (by omega)
  · rw [leadF_two τ (i := t) (by omega), h1, hh]; ring

variable {τ} in
/-- For the proof that `Z` is an upper chain it is enough to check the leading terms. -/
theorem upperChain_of_lead {K : Kind} {t : ℤ} {Z : Finset ℤ}
    (h1 : ∀ k ∈ Z, 0 < k ∧ k < t ∧ 0 < D (lead K τ) 0 k t)
    (h2 : ∀ k, 0 < k → k < t → 0 ≤ D (lead K τ) 0 k t →
      ∀ p ∈ insert 0 (insert t Z), ∀ q ∈ insert 0 (insert t Z), p < k → k < q →
        0 < D (lead K τ) p k q) : UpperChain K τ t Z :=
  ⟨fun k hk => ⟨(h1 k hk).1, (h1 k hk).2.1, above_of_lead K τ (h1 k hk).2.2⟩,
    fun k a b c p hp q hq d e =>
      above_of_lead K τ (h2 k a b (lead_nonneg_of_above K τ c) p hp q hq d e)⟩

variable {τ} in
/-- What we use of a chain with the only interior vertex `z`; see (13) in the paper. -/
theorem UpperChain.block {K : Kind} {t z : ℤ} (h : UpperChain K τ t {z}) :
    0 < z ∧ z < t ∧ 0 ≤ D (lead K τ) 0 z t ∧
    ∀ k, 0 < k → k < t → 0 < D (lead K τ) 0 k t →
      (k < z → 0 ≤ D (lead K τ) 0 k z) ∧ (z < k → 0 ≤ D (lead K τ) z k t) := by
  obtain ⟨h1, h2, h3⟩ := h.1 z (by simp)
  refine ⟨h1, h2, lead_nonneg_of_above K τ h3, fun k a b c => ⟨fun d => ?_, fun d => ?_⟩⟩
  · exact lead_nonneg_of_above K τ (h.2 k a b (above_of_lead K τ c) 0 (by simp) z (by simp) a d)
  · exact lead_nonneg_of_above K τ (h.2 k a b (above_of_lead K τ c) z (by simp) t (by simp) d b)

end Lax219221Proofs

namespace Lax219221.OneLineHoles.UpperChain
export Lax219221Proofs.UpperChain (block)
end Lax219221.OneLineHoles.UpperChain

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
open Polynomial Finset

variable (τ : Signature)

theorem four_cases {t : ℤ} (ht : t % 2 = 1) (k : ℤ) :
    k % 4 = 0 ∨ k % 4 = 2 ∨ (k - t) % 4 = 0 ∨ (k - t) % 4 = 2 := by omega

variable {τ} in
theorem U_pair {t l h a b ga gb : ℤ} (ht : t % 2 = 1) (H : Heights τ t l h)
    (ga' : lead .F τ a = ga) (gb' : lead .F τ b = gb) (hab : a < b)
    (h1 : 0 < a ∧ a < t ∧ 0 < ga * t - l * (t - a) - h * a)
    (h2 : 0 < b ∧ b < t ∧ 0 < gb * t - l * (t - b) - h * b)
    (h3 : ∀ k g, 0 < k → k < t → (k % 4 = 0 ∧ g = l ∨ k % 4 = 2 ∧ g = -4 - l ∨
      (k - t) % 4 = 0 ∧ g = h ∨ (k - t) % 4 = 2 ∧ g = 4 - h) → 0 ≤ g * t - l * (t - k) - h * k →
      (0 < g * t - l * (t - k) - h * k) ∧ (k < a → 0 < g * a - l * (a - k) - ga * k) ∧
      (k < b → 0 < g * b - l * (b - k) - gb * k) ∧
      (a < k → 0 < g * (t - a) - ga * (t - k) - h * (k - a)) ∧
      (b < k → 0 < g * (t - b) - gb * (t - k) - h * (k - b)) ∧
      (a < k → k < b → 0 < g * (b - a) - ga * (b - k) - gb * (k - a)))
    (h4 : ∀ z g, 0 < z → z < t → (z % 4 = 0 ∧ g = l ∨ z % 4 = 2 ∧ g = -4 - l ∨
      (z - t) % 4 = 0 ∧ g = h ∨ (z - t) % 4 = 2 ∧ g = 4 - h) → 0 ≤ g * t - l * (t - z) - h * z →
      (a < z → 0 ≤ ga * z - l * (z - a) - g * a) →
      (z < a → 0 ≤ ga * (t - z) - g * (t - a) - h * (a - z)) →
      (b < z → 0 ≤ gb * z - l * (z - b) - g * b) →
      (z < b → 0 ≤ gb * (t - z) - g * (t - b) - h * (b - z)) → z = a ∨ z = b) :
    U .F τ t = (1 + X) ^ 2 := by
  have e0 : lead .F τ 0 = l := (H 0).1 (by simp)
  have et : lead .F τ t = h := (H t).2.2.1 (by simp)
  have hc : ∀ k, k % 4 = 0 ∧ lead .F τ k = l ∨ k % 4 = 2 ∧ lead .F τ k = -4 - l ∨
      (k - t) % 4 = 0 ∧ lead .F τ k = h ∨ (k - t) % 4 = 2 ∧ lead .F τ k = 4 - h := by
    intro k
    obtain ⟨a1, a2, a3, a4⟩ := H k
    rcases four_cases ht k with p | p | p | p
    · exact Or.inl ⟨p, a1 p⟩
    · exact Or.inr (Or.inl ⟨p, a2 p⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, a3 p⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, a4 p⟩))
  have hcard : ({a, b} : Finset ℤ).card = 2 := card_pair hab.ne
  rw [← hcard]
  refine U_eq_pow .F τ (upperChain_of_lead ?_ ?_) ?_
  · intro k hk
    rw [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa only [D, e0, et, ga', sub_zero] using h1
    · simpa only [D, e0, et, gb', sub_zero] using h2
  · intro k k1 k2 k3 p hp q hq k4 k5
    simp only [D, e0, et, sub_zero] at k3
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h3 k _ k1 k2 (hc k) k3
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd k5 (by omega)
      | exact absurd k4 (by omega)
      | (simp only [D, e0, et, ga', gb', sub_zero]
         first
         | exact c1
         | exact c2 k5
         | exact c3 k5
         | exact c4 k4
         | exact c5 k4
         | exact c6 k4 k5)
  · intro z hz
    obtain ⟨z1, z2, z3, z4⟩ := hz.block
    have za := z4 a h1.1 h1.2.1 (by simpa only [D, e0, et, ga', sub_zero] using h1.2.2)
    have zb := z4 b h2.1 h2.2.1 (by simpa only [D, e0, et, gb', sub_zero] using h2.2.2)
    simp only [D, e0, et, ga', gb', sub_zero] at z3 za zb
    rw [mem_insert, mem_singleton]
    exact h4 z _ z1 z2 (hc z) z3 za.1 za.2 zb.1 zb.2

variable {τ} in
/-- `b` is the only possible interior vertex; `a` is another number above `0 t`, or `a ≤ 0`. -/
theorem U_single {t l h a b ga gb : ℤ} (ht : t % 2 = 1) (H : Heights τ t l h)
    (ga' : lead .F τ a = ga) (gb' : lead .F τ b = gb)
    (h1 : 0 < a → a < t ∧ 0 < ga * t - l * (t - a) - h * a)
    (h2 : 0 < b ∧ b < t ∧ 0 < gb * t - l * (t - b) - h * b)
    (h3 : ∀ k g, 0 < k → k < t → (k % 4 = 0 ∧ g = l ∨ k % 4 = 2 ∧ g = -4 - l ∨
      (k - t) % 4 = 0 ∧ g = h ∨ (k - t) % 4 = 2 ∧ g = 4 - h) → 0 ≤ g * t - l * (t - k) - h * k →
      (0 < g * t - l * (t - k) - h * k) ∧
      (k < b → 0 < g * b - l * (b - k) - gb * k) ∧
      (b < k → 0 < g * (t - b) - gb * (t - k) - h * (k - b)))
    (h4 : ∀ z g, 0 < z → z < t → (z % 4 = 0 ∧ g = l ∨ z % 4 = 2 ∧ g = -4 - l ∨
      (z - t) % 4 = 0 ∧ g = h ∨ (z - t) % 4 = 2 ∧ g = 4 - h) → 0 ≤ g * t - l * (t - z) - h * z →
      (0 < a → a < z → 0 ≤ ga * z - l * (z - a) - g * a) →
      (0 < a → z < a → 0 ≤ ga * (t - z) - g * (t - a) - h * (a - z)) →
      (b < z → 0 ≤ gb * z - l * (z - b) - g * b) →
      (z < b → 0 ≤ gb * (t - z) - g * (t - b) - h * (b - z)) → z = b) :
    U .F τ t = 1 + X := by
  have e0 : lead .F τ 0 = l := (H 0).1 (by simp)
  have et : lead .F τ t = h := (H t).2.2.1 (by simp)
  have hc : ∀ k, k % 4 = 0 ∧ lead .F τ k = l ∨ k % 4 = 2 ∧ lead .F τ k = -4 - l ∨
      (k - t) % 4 = 0 ∧ lead .F τ k = h ∨ (k - t) % 4 = 2 ∧ lead .F τ k = 4 - h := by
    intro k
    obtain ⟨a1, a2, a3, a4⟩ := H k
    rcases four_cases ht k with p | p | p | p
    · exact Or.inl ⟨p, a1 p⟩
    · exact Or.inr (Or.inl ⟨p, a2 p⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, a3 p⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, a4 p⟩))
  rw [← pow_one (1 + X), ← card_singleton b]
  refine U_eq_pow .F τ (upperChain_of_lead ?_ ?_) ?_
  · intro k hk
    rw [mem_singleton] at hk
    subst hk
    simpa only [D, e0, et, gb', sub_zero] using h2
  · intro k k1 k2 k3 p hp q hq k4 k5
    simp only [D, e0, et, sub_zero] at k3
    obtain ⟨c1, c2, c3⟩ := h3 k _ k1 k2 (hc k) k3
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
      | exact absurd k5 (by omega)
      | exact absurd k4 (by omega)
      | (simp only [D, e0, et, gb', sub_zero]
         first
         | exact c1
         | exact c2 k5
         | exact c3 k4)
  · intro z hz
    obtain ⟨z1, z2, z3, z4⟩ := hz.block
    have za := fun h0 : 0 < a =>
      z4 a h0 (h1 h0).1 (by simpa only [D, e0, et, ga', sub_zero] using (h1 h0).2)
    have zb := z4 b h2.1 h2.2.1 (by simpa only [D, e0, et, gb', sub_zero] using h2.2.2)
    simp only [D, e0, et, ga', gb', sub_zero] at z3 za zb
    rw [mem_singleton]
    exact h4 z _ z1 z2 (hc z) z3 (fun h => (za h).1) (fun h => (za h).2) zb.1 zb.2

end Lax219221Proofs
