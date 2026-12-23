import Lax219221.Caps
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221Proofs.Block

/-!
# The numbers of caps with two and with three elements
-/

namespace Lax219221Proofs

open Lax219221.Caps Lax219221.Signatures
open Lax219221.PowersOfTwo (B)
open Polynomial Finset

variable (K : Kind) (τ : Signature)

open Classical in
/-- The number of the caps with `r` elements in an interval of `2^μ` consecutive integers is a
coefficient of the polynomial `B_μ`. -/
theorem card_caps (c : ℤ) (μ r : ℕ) :
    (((Ico c (c + 2 ^ μ)).powerset.filter fun S : Finset ℤ =>
      S.card = r ∧ IsCap K τ (S : Set ℤ)).card : ℚ) = (B μ).coeff r := by
  have hf : Function.Injective fun i : ℤ => c + i := fun a b h => by simpa using h
  have hp : (0 : ℤ) < 2 ^ μ := by positivity
  have h : ((Ico c (c + 2 ^ μ)).powerset.filter fun S : Finset ℤ =>
      S.card = r ∧ IsCap K τ (S : Set ℤ)) =
      ((blockCaps K (τ.shift c) (2 ^ μ)).filter fun S => r = S.card).image
        (Finset.image fun i : ℤ => c + i) := by
    ext S
    simp only [blockCaps, mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : (S.image fun i : ℤ => i - c).image (fun i : ℤ => c + i) = S := by
        rw [image_image]
        have : ((fun i : ℤ => c + i) ∘ fun i : ℤ => i - c) = id := by funext i; simp
        rw [this, image_id]
      refine ⟨S.image fun i : ℤ => i - c, ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩, h4⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        have := mem_Ico.1 (h1 hy)
        rw [mem_Ico]; push_cast; omega
      · rw [isCap_shift, h4]; exact h3
      · rw [card_image_of_injective _ fun a b h => by simpa using h]; exact h2.symm
    · rintro ⟨T, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨fun x hx => ?_, ?_, (isCap_shift K τ c T).1 h2⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        have := mem_Ico.1 (h1 hy)
        push_cast at this
        rw [mem_Ico]; omega
      · rw [card_image_of_injective _ hf]; exact h3.symm
  rw [h, card_image_of_injective _ (image_injective hf), card_filter,
    ← blockCaps_sum K (τ.shift c) μ, Polynomial.finsetSum_coeff]
  push_cast
  exact sum_congr rfl fun S _ => by rw [coeff_X_pow]

open Classical in
/--
---
conclusion: Lax219221.Caps.card_caps_two
---
The caps in the interval are sorted by their last element $n$, and the caps with the last element $n$ are determined by the
numbers $e$ with $n\in K_e$. The number of elements of $K_e$ in the interval is $2^{\mu-e}$ for $e\le\mu$. The result is
the coefficient of $q^2$ in $B_\mu(q)$.
-/
theorem card_caps_two_proof (c : ℤ) (μ : ℕ) :
    (((Finset.Ico c (c + 2 ^ μ)).powerset.filter fun S : Finset ℤ =>
      S.card = 2 ∧ IsCap K τ (S : Set ℤ)).card : ℤ) = 2 ^ (μ + 1) - μ - 2 := by
  have h := card_caps K τ c μ 2
  have h2 : (B μ).coeff 2 = (2 : ℚ) ^ (μ + 1) - μ - 2 := by
    simp [B, coeff_one, coeff_X, coeff_X_pow, -map_sub, -map_pow, -map_add]
  rw [h2] at h
  exact_mod_cast h

open Classical in
/--
---
conclusion: Lax219221.Caps.card_caps_three
---
The coefficient of $q^3$ in $B_\mu(q)$ is determined in the same way as the coefficient of $q^2$.
-/
theorem card_caps_three_proof (c : ℤ) (μ : ℕ) :
    (((Finset.Ico c (c + 2 ^ μ)).powerset.filter fun S : Finset ℤ =>
      S.card = 3 ∧ IsCap K τ (S : Set ℤ)).card : ℤ) = 2 ^ μ - μ - 1 := by
  have h := card_caps K τ c μ 3
  have h2 : (B μ).coeff 3 = (2 : ℚ) ^ μ - μ - 1 := by
    simp [B, coeff_one, coeff_X, coeff_X_pow, -map_sub, -map_pow, -map_add]
  rw [h2] at h
  exact_mod_cast h

end Lax219221Proofs
