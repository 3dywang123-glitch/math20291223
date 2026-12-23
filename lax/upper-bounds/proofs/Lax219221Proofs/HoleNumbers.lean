import Lax219221.HoleNumbers
import Lax219221.PerturbedGrid
import Lax219221.PointSets
import Lax219221.RemovingPoints
import Lax219221Proofs.Cut
import Lax219221Proofs.Geo

/-!
# The functions `h_k` are monotone
-/

namespace Lax219221Proofs

open Lax219221.HoleNumbers (h)
open Lax219221.PerturbedGrid (cr)
open Lax219221.PointSets (Plane GeneralPosition numHoles)
open Lax219221.RemovingPoints (exists_subset)
open Finset

/-- There are sets of `n` points in general position: points on a parabola. -/
theorem exists_generalPosition (n : ℕ) : ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n := by
  classical
  let q : ℕ → Plane := fun i => !₂[(i : ℝ), (i : ℝ) ^ 2]
  have q0 : ∀ i, q i 0 = i := fun i => by simp [q]
  have q1 : ∀ i, q i 1 = (i : ℝ) ^ 2 := fun i => by simp [q]
  have inj : Function.Injective q := fun a b h => by
    have := congrArg (fun p : Plane => p 0) h
    simp only [q0] at this
    exact_mod_cast this
  refine ⟨(range n).image q, ?_, by rw [card_image_of_injective _ inj, card_range]⟩
  intro a ha b hb c hc h1 h2 h3 hcol
  obtain ⟨i, -, rfl⟩ := mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := mem_image.1 hb
  obtain ⟨k, -, rfl⟩ := mem_image.1 hc
  have h := cr_eq_zero hcol
  have ne : ∀ {i j : ℕ}, q i ≠ q j → (j : ℝ) - i ≠ 0 := fun h h' => h (by
    rw [Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h')])
  have e : cr (q i) (q j) (q k) = ((j : ℝ) - i) * (((k : ℝ) - i) * ((k : ℝ) - j)) := by
    simp only [cr, q0, q1]; ring
  rw [e] at h
  exact mul_ne_zero (ne h1) (mul_ne_zero (ne h2) (ne h3)) h

/--
---
conclusion: Lax219221.RemovingPoints.h_le_h_succ
---
Take a set of $n+1$ points in general position with $h_k(n+1)$ holes and remove a vertex of its convex hull.
-/
theorem h_le_h_succ_proof (k n : ℕ) : h k n ≤ h k (n + 1) := by
  obtain ⟨P₀, g₀, c₀⟩ := exists_generalPosition (n + 1)
  have hne : {m | ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n + 1 ∧
      numHoles k P = m}.Nonempty := ⟨_, P₀, g₀, c₀, rfl⟩
  obtain ⟨P, g, hc, hP⟩ := Nat.sInf_mem hne
  have hP : numHoles k P = h k (n + 1) := hP
  obtain ⟨Q, -, h1, h2, h3⟩ := exists_subset 1 g hc
  rw [← hP]
  have h4 : h k n ≤ numHoles k Q := Nat.sInf_le ⟨Q, h1, h2, rfl⟩
  exact h4.trans (h3 k)

end Lax219221Proofs
