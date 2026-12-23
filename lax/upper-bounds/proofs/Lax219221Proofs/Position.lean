import Lax219221.Position
import Lax219221.Signatures
import Lax219221Proofs.Signature

/-!
# The leading terms
-/

namespace Lax219221Proofs

open Lax219221.Position Lax219221.Signatures

variable (K : Kind) (τ : Signature)

/-- Three signs `a, b, c` at the places `x`, `x + m`, `x + m + n`. The signs at two places are equal if and
only if the distance is even. If `m` and `n` are not both even, then the points are not collinear. -/
theorem sign_ne_zero {m n a b c : ℤ} (hm : 0 < m) (hn : 0 < n) (h : ¬(m % 2 = 0 ∧ n % 2 = 0))
    (ha : a = 1 ∨ a = -1) (h1 : m % 2 = 0 → b = a) (h2 : m % 2 = 1 → b = -a)
    (h3 : n % 2 = 0 → c = b) (h4 : n % 2 = 1 → c = -b) : b * (m + n) - a * n - c * m ≠ 0 := by
  rcases Int.emod_two_eq_zero_or_one m with p | p <;>
    rcases Int.emod_two_eq_zero_or_one n with q | q
  · exact absurd ⟨p, q⟩ h
  · obtain rfl := h1 p
    obtain rfl := h4 q
    rcases ha with rfl | rfl <;> omega
  · obtain rfl := h2 p
    obtain rfl := h3 q
    rcases ha with rfl | rfl <;> omega
  · obtain rfl := h2 p
    obtain rfl := h4 q
    rcases ha with rfl | rfl <;> omega

/--
---
conclusion: Lax219221.Position.leading_ne_zero
---
If $i,k,j$ do not have the same parity, the signs $\tau_0(i),\tau_0(k),\tau_0(j)$ are not all equal, and the eight
possible cases are checked. If they have the same parity, then only the type $F$ is left. The terms with $\tau_0$ cancel, and the
signs of $\tau_1$ behave in the same way with respect to the halves of the differences.
-/
theorem leading_ne_zero_proof {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬(modulus K ∣ k - i ∧ modulus K ∣ j - k)) : D (coeff τ K 0) i k j ≠ 0 := by
  by_cases hp : (k - i) % 2 = 0 ∧ (j - k) % 2 = 0
  · obtain ⟨p, q⟩ := hp
    cases K with
    | G => exact absurd ⟨Int.dvd_of_emod_eq_zero p, Int.dvd_of_emod_eq_zero q⟩ h
    | H => exact absurd ⟨Int.dvd_of_emod_eq_zero p, Int.dvd_of_emod_eq_zero q⟩ h
    | F =>
      obtain ⟨m, hm⟩ : ∃ m, k - i = 2 * m := ⟨(k - i) / 2, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, j - k = 2 * n := ⟨(j - k) / 2, by omega⟩
      have h3 := sign_ne_zero (m := m) (n := n) (a := τ.s 1 i) (b := τ.s 1 k) (c := τ.s 1 j)
        (by omega) (by omega)
        (fun h' => h ⟨by simp only [modulus]; omega, by simp only [modulus]; omega⟩) (τ.sign 1 i)
        (fun h' => τ.s1_eq (by omega)) (fun h' => τ.s1_neg (by omega))
        (fun h' => τ.s1_eq (by omega)) (fun h' => τ.s1_neg (by omega))
      have e1 : τ.s 0 k = τ.s 0 i := τ.s0_eq p
      have e2 : τ.s 0 j = τ.s 0 k := τ.s0_eq q
      intro h4
      apply h3
      simp only [D, coeff, Nat.mul_zero, Nat.zero_add, e2, e1] at h4
      rw [show j - i = 2 * (m + n) by omega, hm, hn] at h4
      linarith
  · exact lead_ne_zero_of_parity K τ h1 h2 hp

/--
---
conclusion: Lax219221.Position.above_iff_leading
---
The first coefficient of the series is not zero, so it is the first non-zero coefficient.
-/
theorem above_iff_leading_proof {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬(modulus K ∣ k - i ∧ modulus K ∣ j - k)) :
    Above K τ i k j ↔ 0 < D (coeff τ K 0) i k j :=
  lexPos_lead (leading_ne_zero K τ h1 h2 h)

/-- The leading terms decide if the three numbers do not have the same parity. -/
theorem above_lead {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬((k - i) % 2 = 0 ∧ (j - k) % 2 = 0)) :
    Above K τ i k j ↔ 0 < D (coeff τ K 0) i k j :=
  above_iff_leading K τ h1 h2 fun h' => h (by
    obtain ⟨a, b⟩ := h'
    cases K <;> simp only [modulus] at a b <;> omega)

end Lax219221Proofs
