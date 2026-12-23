import Lax363997.AddedPoints
import Lax363997.LongMembers
import Lax363997Proofs.Scaling

/-!
# Stability under adding points
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.ClosePairs Real

/--
---
conclusion: Lax363997.AddedPoints.card_ge
---
The bound for the members of large diameter is applied to $P\cap K$ and the set $Z$, with a suitable $\rho$.
-/
theorem AddedPoints.card_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P Q Z : Finset Plane} (hP : GeneralPosition P) {K : Set Plane} (hK : Convex ℝ K)
    (hPK' : (P : Set Plane) ∩ K = (Q : Set Plane) ∪ (Z : Set Plane)) (hQZ : Disjoint Q Z)
    (hQ : 4 * g ≤ Q.card) (hZ : (Z.card : ℝ) ≤ Q.card / (2 * g)) :
    h * (Q.card : ℝ) ^ 3 / (1024 * π ^ 2 * g ^ 4 * spread Q ^ 2) ≤ (𝓛.family P).card := by
  classical
  have hPK : ((Q ∪ Z : Finset Plane) : Set Plane) = (P : Set Plane) ∩ K := by
    rw [hPK', Finset.coe_union]
  have hg : 2 ≤ g := h𝓛.1
  have hQcard : 2 ≤ Q.card := by omega
  have hsub : Q ∪ Z ⊆ P := fun x hx => ((Set.ext_iff.1 hPK x).1 hx).1
  have hsdiff : (Q ∪ Z) \ Z = Q := by
    rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hQZ]
  have hgR : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hNR : (0 : ℝ) < Q.card := by exact_mod_cast (by omega : 0 < Q.card)
  have hN4 : 4 * (g : ℝ) ≤ Q.card := by exact_mod_cast hQ
  -- `m - z ≥ N / (4 g)`
  have hm : (Q.card : ℝ) / (4 * g) ≤ (((Q ∪ Z).card / g : ℕ) : ℝ) - Z.card := by
    have h1 : (Q ∪ Z).card = Q.card + Z.card := Finset.card_union_of_disjoint hQZ
    have h2 : (Q ∪ Z).card < g * ((Q ∪ Z).card / g) + g := by
      have h3 := Nat.div_add_mod (Q ∪ Z).card g
      have h4 := Nat.mod_lt (Q ∪ Z).card (by omega : g > 0)
      omega
    have h5 : (Q.card : ℝ) < g * ((((Q ∪ Z).card / g : ℕ) : ℝ) + 1) := by
      have h6 : Q.card < g * ((Q ∪ Z).card / g) + g := by omega
      have h7 : (Q.card : ℝ) < g * (((Q ∪ Z).card / g : ℕ) : ℝ) + g := by exact_mod_cast h6
      linarith
    have h8 : (Q.card : ℝ) / g < (((Q ∪ Z).card / g : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hgR]
      linarith
    have h9 : (1 : ℝ) ≤ Q.card / (4 * g) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h10 : (Q.card : ℝ) / g = 4 * (Q.card / (4 * g)) := by
      field_simp
    have h11 : (Q.card : ℝ) / (2 * g) = 2 * (Q.card / (4 * g)) := by
      field_simp
      ring
    linarith
  have hN0 : (0 : ℝ) < Q.card / (4 * g) := by positivity
  have hZm : Z.card < (Q ∪ Z).card / g := by
    have h1 : (Z.card : ℝ) < (((Q ∪ Z).card / g : ℕ) : ℝ) := by linarith
    exact_mod_cast h1
  have hD : 0 < diam Q := diam_pos hQcard
  have hδ : 0 < minDist Q := minDist_pos hQcard
  have hπ := pi_pos
  -- the choice of `ρ`
  set N : ℝ := (Q.card : ℝ) with hNdef
  set D := diam Q with hDdef
  set δ := minDist Q with hδdef
  set A : ℝ := N ^ 2 / (8 * π * g ^ 2 * D) with hAdef
  have hA : 0 < A := by positivity
  set ρ : ℝ := A * δ ^ 2 / (8 * N) with hρdef
  have hρ : 0 < ρ := by positivity
  have h5 := Lax363997.LongMembers.card_long_ge 𝓛 h𝓛 (generalPosition_subset hP hsub) Finset.subset_union_right hZm hρ
  rw [hsdiff] at h5
  have hE := energy_le (Q := Q) hδ (fun p hp q hq hpq => minDist_le_dist hp hq hpq) hρ
  rw [← hNdef] at hE
  rw [← hDdef] at h5
  have h6 : A ≤ 2 * ((((Q ∪ Z).card / g : ℕ) : ℝ) - Z.card) ^ 2 / (π * D) := by
    have h7 : A = 2 * (N / (4 * g)) ^ 2 / (π * D) := by
      rw [hAdef]
      field_simp
      ring
    rw [h7]
    gcongr
  have h8 : 4 * N * ρ / δ ^ 2 = A / 2 := by
    rw [hρdef]
    field_simp
    ring
  have h9 : h * N ^ 3 / (1024 * π ^ 2 * g ^ 4 * spread Q ^ 2) = h * ρ * (A / 2) := by
    unfold spread
    rw [← hDdef, ← hδdef, hρdef, hAdef]
    field_simp
    ring
  rw [h9]
  have h10 : h * ρ * (A / 2) ≤ h * ρ * (2 * ((((Q ∪ Z).card / g : ℕ) : ℝ) - Z.card) ^ 2 / (π * D) -
      energy ρ Q) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [h8] at hE
    linarith
  refine h10.trans (h5.trans ?_)
  have h11 : 𝓛.family (Q ∪ Z) ⊆ 𝓛.family P := 𝓛.hereditary P hP K hK (Q ∪ Z) hPK
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_le_card h11)

end Lax363997Proofs
