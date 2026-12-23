import Lax219221.Caps
import Lax219221.OpenPairs
import Lax219221.Position
import Lax219221.Signatures
import Lax219221Proofs.Real
import Lax219221Proofs.Open

/-!
# The position of the common element of two open pairs, and caps

`IsCap` asks that all pairs are open down. In the text this is asked for consecutive elements only, and each
inner element has to lie above its two neighbours. Here the two versions are compared, by means of the real
functions with a small `δ`.
-/

namespace Lax219221Proofs

open Lax219221.Caps Lax219221.OpenPairs Lax219221.Position Lax219221.Signatures

variable {K : Kind} {τ : Signature}

/-- Lies `k` above `i j`, and `j` above `i l`, then `k` lies above `i l`; and symmetrically. -/
theorem above_trans {i j l : ℤ} (h : Above K τ i j l) :
    (∀ k, i < k → k < j → j < l → Above K τ i k j → Above K τ i k l) ∧
    (∀ k, i < j → j < k → k < l → Above K τ j k l → Above K τ i k l) := by
  have key : ∀ {a b c : ℤ}, a < b → b < c → i ≤ a → c ≤ l →
      (RAbove (fn K τ (1 / (12 * ((l : ℝ) - i) + 2))) a b c ↔ Above K τ a b c) := by
    intro a b c h1 h2 h3 h4
    have e1 : (a : ℝ) < b := by exact_mod_cast h1
    have e2 : (b : ℝ) < c := by exact_mod_cast h2
    have e3 : (i : ℝ) ≤ a := by exact_mod_cast h3
    have e4 : (c : ℝ) ≤ l := by exact_mod_cast h4
    refine (rAbove_iff h1 h2 (by apply one_div_pos.2; linarith) ?_).1
    rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  constructor
  · intro k h1 h2 h3 h4
    rw [← key (by omega) (by omega) le_rfl le_rfl] at h ⊢
    rw [← key h1 h2 le_rfl h3.le] at h4
    have e1 : (i : ℝ) < k := by exact_mod_cast h1
    have e2 : (k : ℝ) < j := by exact_mod_cast h2
    have e3 : (j : ℝ) < l := by exact_mod_cast h3
    unfold RAbove at h h4 ⊢
    refine lt_of_mul_lt_mul_left (a := (j : ℝ) - i) ?_ (by linarith)
    have i1 := mul_lt_mul_of_pos_right h4 (show (0 : ℝ) < l - i by linarith)
    have i2 := mul_lt_mul_of_pos_right h (show (0 : ℝ) < k - i by linarith)
    linarith
  · intro k h1 h2 h3 h4
    rw [← key (by omega) (by omega) le_rfl le_rfl] at h ⊢
    rw [← key h2 h3 h1.le le_rfl] at h4
    have e1 : (i : ℝ) < j := by exact_mod_cast h1
    have e2 : (j : ℝ) < k := by exact_mod_cast h2
    have e3 : (k : ℝ) < l := by exact_mod_cast h3
    unfold RAbove at h h4 ⊢
    refine lt_of_mul_lt_mul_left (a := (l : ℝ) - j) ?_ (by linarith)
    have i1 := mul_lt_mul_of_pos_right h4 (show (0 : ℝ) < l - i by linarith)
    have i2 := mul_lt_mul_of_pos_right h (show (0 : ℝ) < l - k by linarith)
    linarith

/-- Two pairs with a common element are open down, and the common element lies above the pair of the
two other elements. Then this pair is open down. -/
theorem openDown_union {i j k : ℤ} (h : i < j) (h' : j < k) (h1 : OpenDown K τ i j)
    (h2 : OpenDown K τ j k) (h3 : Above K τ i j k) : OpenDown K τ i k := by
  intro l a b
  rcases lt_trichotomy l j with c | rfl | c
  · exact (above_trans h3).1 l a c h' (h1 l a c)
  · exact h3
  · exact (above_trans h3).2 l h c b (h2 l c b)

/--
---
conclusion: Lax219221.Caps.isCap_three_iff
---
If $k$ lies above $ij$ and $j$ lies above $il$, then $k$ lies above $il$. This is clear for the real functions
with a small $\delta$. Hence the pair of the first and the last element is open down, too.
-/
theorem isCap_three_iff_proof {i j k : ℤ} (h : i < j) (h' : j < k) : IsCap K τ {i, j, k} ↔
    OpenDown K τ i j ∧ OpenDown K τ j k ∧ Above K τ i j k := by
  constructor
  · exact fun H => ⟨H i (by simp) j (by simp) h, H j (by simp) k (by simp) h',
      H i (by simp) k (by simp) (by omega) j h h'⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 := openDown_union h h' h1 h2 h3
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | omega | assumption

/--
---
conclusion: Lax219221.OpenPairs.above_iff_of_open
---
If $j$ lies above $ik$, then the pair $ik$ is open down, so $2^e+2^{e'}$ is a power of $2$ and $e=e'$. For $e=e'$ the
statement is reduced to the case $e=0$ by passing to the restrictions to the parity classes.
-/
theorem above_iff_of_open_proof {i j k : ℤ} {e e' : ℕ} (hi : j - i = 2 ^ e) (hk : k - j = 2 ^ e')
    (h1 : OpenDown K τ i j) (h2 : OpenDown K τ j k) :
    Above K τ i j k ↔ e = e' ∧ ¬InK τ (e + 1) j := by
  have p1 : (0 : ℤ) < 2 ^ e := by positivity
  have p2 : (0 : ℤ) < 2 ^ e' := by positivity
  have hij : i < j := by omega
  have hjk : j < k := by omega
  have pw : ∀ {a b : ℕ}, (2 : ℤ) ^ a = 2 ^ b → a = b := fun h =>
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  have ki : InK τ e i := by
    obtain ⟨a, ha, ha'⟩ := (openDown_iff K τ hij).1 h1
    rwa [pw (hi.symm.trans ha)]
  have mid := above_mid K τ i e ki
  have ej : j = i + 2 ^ e := by omega
  constructor
  · intro h
    obtain ⟨c, hc, -⟩ := (openDown_iff K τ (hij.trans hjk)).1 (openDown_union hij hjk h1 h2 h)
    obtain ⟨rfl, rfl⟩ := pow_two_add (a := e) (b := e') (c := c) (by linarith)
    have ek : k = i + 2 ^ (e + 1) := by linarith
    refine ⟨rfl, ?_⟩
    rw [ej, ← mid, ← ej, ← ek]; exact h
  · rintro ⟨rfl, h⟩
    have ek : k = i + 2 ^ (e + 1) := by rw [pow_succ]; omega
    rw [ej, ← mid, ← ej, ← ek] at h; exact h

/--
---
conclusion: Lax219221.Caps.no_four
---
Let $j-i=2^a$, $k-j=2^b$ and $l-k=2^c$. The position of $j$ and of $k$ above their neighbours implies $a=b=c$ and
$j\notin K_{a+1}$. But the last three elements form a cap, so $j\in K_{a+1}$.
-/
theorem no_four_proof {i j k l : ℤ} (h1 : i < j) (h2 : j < k) (h3 : k < l) (o1 : OpenDown K τ i j)
    (o2 : OpenDown K τ j k) (o3 : OpenDown K τ k l) (a1 : Above K τ i j k) (a2 : Above K τ j k l) :
    False := by
  obtain ⟨a, ha, ha'⟩ := (openDown_iff K τ h1).1 o1
  obtain ⟨b, hb, hb'⟩ := (openDown_iff K τ h2).1 o2
  obtain ⟨c, hc, hc'⟩ := (openDown_iff K τ h3).1 o3
  obtain ⟨rfl, n1⟩ := (above_iff_of_open ha hb o1 o2).1 a1
  obtain ⟨rfl, n2⟩ := (above_iff_of_open hb hc o2 o3).1 a2
  -- the second pair of a cap starts outside `K_{e+1}`, and the third one would, too
  obtain ⟨d, hd, -, hd'⟩ := (cap_three K τ h2 h3).1 ((isCap_three_iff h2 h3).2 ⟨o2, o3, a2⟩)
  have : d = a := Nat.pow_right_injective le_rfl (by
    have : (2 : ℤ) ^ d = 2 ^ a := by omega
    exact_mod_cast this)
  exact n1 (this ▸ hd')

end Lax219221Proofs
