import Lax219221Proofs.Period
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

/-!
# Counting the second coordinates

The first coordinates of a pattern `A, v, w` with `det v w = 1` are given. If the leftmost and the
rightmost point have the distance `D` in the horizontal direction, then there are at most
`L (L / D + 1)` possibilities for the second coordinates in a grid with `L` rows.
-/

namespace Lax219221Proofs

open Finset

theorem res_av {D : ℕ} (hD : 0 < D) (v : ℤ) :
    av D (fun x => if x % D = v % D then 1 else 0) = 1 / D := by
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have h1 := Int.emod_nonneg v hD'.ne'
  have h2 := Int.emod_lt_of_pos v hD'
  rw [av]
  congr 1
  rw [sum_eq_single_of_mem (v % D).toNat (mem_range.2 (by omega))]
  · rw [if_pos]
    rw [Int.toNat_of_nonneg h1, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · intro j hj hj'
    rw [if_neg]
    intro h
    rw [Int.emod_eq_of_lt (by omega) (by have := mem_range.1 hj; omega)] at h
    omega

theorem res_count {D L : ℕ} (hD : 0 < D) (v : ℤ) :
    ((((Ico 0 (L : ℤ)).filter fun x => x % D = v % D).card : ℕ) : ℝ) ≤ L / D + 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have per : Per D (fun x : ℤ => if x % D = v % D then (1 : ℝ) else 0) := fun x => by simp
  have := per.sum_le' hD (fun x => by split_ifs <;> norm_num) (T := Ico 0 (L : ℤ)) (n := L)
    subset_rfl (by simp) (by positivity)
  rw [res_av hD] at this
  rw [card_filter]; push_cast
  refine this.trans (le_of_eq ?_)
  field_simp

/-- The number of possibilities for the second coordinates `(y, b, b')` of `A`, `v`, `w`; the
leftmost point is `A + γ v + δ w`, and the vector to the rightmost point is `α v + β w`. -/
theorem y_count {a a' α β γ δ : ℤ} {D L : ℕ} (hD : (D : ℤ) = α * a + β * a') (h1 : 0 < D)
    {T : Finset (ℤ × ℤ × ℤ)} (hd : ∀ t ∈ T, a * t.2.2 - t.2.1 * a' = 1)
    (h2 : ∀ t ∈ T, 0 ≤ t.1 + γ * t.2.1 + δ * t.2.2 ∧ t.1 + γ * t.2.1 + δ * t.2.2 < L)
    (h3 : ∀ t ∈ T, 0 ≤ t.1 + γ * t.2.1 + δ * t.2.2 + (α * t.2.1 + β * t.2.2) ∧
      t.1 + γ * t.2.1 + δ * t.2.2 + (α * t.2.1 + β * t.2.2) < L) :
    (T.card : ℝ) ≤ L * (L / D + 1) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp; positivity
  have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast h1.ne'
  rw [card_eq_sum_card_fiberwise (f := fun t => t.1 + γ * t.2.1 + δ * t.2.2) (t := Ico 0 (L : ℤ))
    fun t ht => mem_coe.2 (mem_Ico.2 (h2 t ht))]
  push_cast
  have key : ∀ y ∈ Ico 0 (L : ℤ),
      (((T.filter fun t => t.1 + γ * t.2.1 + δ * t.2.2 = y).card : ℕ) : ℝ) ≤ L / D + 1 := by
    intro y _
    refine le_trans ?_ (res_count h1 (y + (α * s.2.1 + β * s.2.2)))
    norm_cast
    refine card_le_card_of_injOn (fun t => t.1 + γ * t.2.1 + δ * t.2.2 + (α * t.2.1 + β * t.2.2))
      ?_ ?_
    · intro t ht
      obtain ⟨ht, hty⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_filter.2 ⟨mem_Ico.2 (h3 t ht), ?_⟩)
      -- the difference is a multiple of `D`
      have e1 := hd t ht
      have e2 := hd s hs
      have key : t.1 + γ * t.2.1 + δ * t.2.2 + (α * t.2.1 + β * t.2.2) =
          y + (α * s.2.1 + β * s.2.2) +
            D * ((t.2.1 - s.2.1) * s.2.2 - (t.2.2 - s.2.2) * s.2.1) := by
        rw [hty, hD]
        have u1 : a * (t.2.2 - s.2.2) = (t.2.1 - s.2.1) * a' := by linarith
        have m1 : a * ((t.2.1 - s.2.1) * s.2.2 - (t.2.2 - s.2.2) * s.2.1) = t.2.1 - s.2.1 := by
          linear_combination (t.2.1 - s.2.1) * e2 - s.2.1 * u1
        have m2 : a' * ((t.2.1 - s.2.1) * s.2.2 - (t.2.2 - s.2.2) * s.2.1) = t.2.2 - s.2.2 := by
          linear_combination (t.2.2 - s.2.2) * e2 - s.2.2 * u1
        linear_combination -α * m1 - β * m2
      change (t.1 + γ * t.2.1 + δ * t.2.2 + (α * t.2.1 + β * t.2.2)) % (D : ℤ) = _
      rw [key, Int.add_mul_emod_self_left]
    · intro t ht t' ht' h
      obtain ⟨ht, hty⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨ht', hty'⟩ := mem_filter.1 (mem_coe.1 ht')
      have e1 := hd t ht
      have e2 := hd t' ht'
      simp only at h
      have e3 : α * (t.2.1 - t'.2.1) + β * (t.2.2 - t'.2.2) = 0 := by linarith
      have u1 : a * (t.2.2 - t'.2.2) = (t.2.1 - t'.2.1) * a' := by linarith
      have z1 : (D : ℤ) * (t.2.1 - t'.2.1) = 0 := by rw [hD]; linear_combination a * e3 - β * u1
      have z2 : (D : ℤ) * (t.2.2 - t'.2.2) = 0 := by rw [hD]; linear_combination a' * e3 + α * u1
      have f1 := sub_eq_zero.1 ((mul_eq_zero.1 z1).resolve_left hD0)
      have f2 := sub_eq_zero.1 ((mul_eq_zero.1 z2).resolve_left hD0)
      refine Prod.ext ?_ (Prod.ext f1 f2)
      rw [f1, f2] at hty; linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_const, Int.card_Ico, nsmul_eq_mul]
  simp

/-- The number of possibilities for the second coordinates `(y, b)` of the first point and of the
direction of a one-line hole. -/
theorem y_count_one {a t L : ℕ} (ha : 0 < a) (ht : 0 < t) {T : Finset (ℤ × ℤ)}
    (h : ∀ q ∈ T, (0 ≤ q.1 ∧ q.1 < L) ∧ (0 ≤ q.1 + t * q.2 ∧ q.1 + t * q.2 < L) ∧
      Int.gcd a q.2 = 1) :
    (T.card : ℝ) ≤ L * ((L / t + 1 + a) * (a.totient / a)) := by
  classical
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [card_eq_sum_card_fiberwise (f := fun q => q.1) (t := Ico 0 (L : ℤ))
    fun q hq => mem_coe.2 (mem_Ico.2 (h q hq).1)]
  push_cast
  have per : Per a (fun x : ℤ => if Int.gcd a x = 1 then (1 : ℝ) else 0) := fun x => by
    simp
  have hav : av a (fun x : ℤ => if Int.gcd a x = 1 then (1 : ℝ) else 0) = a.totient / a := by
    rw [av]; congr 1
    rw [Nat.totient_eq_card_coprime, card_filter]; push_cast
    exact sum_congr rfl fun j _ => if_congr (by rw [Int.gcd_natCast_natCast]) rfl rfl
  have key : ∀ y ∈ Ico 0 (L : ℤ), (((T.filter fun q => q.1 = y).card : ℕ) : ℝ) ≤
      (L / t + 1 + a) * (a.totient / a) := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_Ico.1 hy
    have tz : (0 : ℤ) < t := by exact_mod_cast ht
    have sub : (T.filter fun q => q.1 = y).image (fun q => q.2) ⊆
        (Ico (-(y / t)) ((L - 1 - y) / t + 1)).filter fun x => Int.gcd a x = 1 := by
      intro b hb
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
      obtain ⟨hqT, rfl⟩ := mem_filter.1 hq
      obtain ⟨-, ⟨h1, h2⟩, h3⟩ := h q hqT
      refine mem_filter.2 ⟨mem_Ico.2 ⟨?_, ?_⟩, h3⟩
      · have : -q.2 ≤ q.1 / t := (Int.le_ediv_iff_mul_le tz).2 (by linarith)
        linarith
      · have : q.2 ≤ (L - 1 - q.1) / t := (Int.le_ediv_iff_mul_le tz).2 (by linarith)
        linarith
    have inj : ((T.filter fun q => q.1 = y).image fun q => q.2).card =
        (T.filter fun q => q.1 = y).card := by
      refine card_image_of_injOn fun q hq q' hq' h => ?_
      have h1 := (mem_filter.1 (mem_coe.1 hq)).2
      have h2 := (mem_filter.1 (mem_coe.1 hq')).2
      exact Prod.ext (h1.trans h2.symm) h
    rw [← inj, ← hav]
    refine le_trans (Nat.cast_le.2 (card_le_card sub)) ?_
    rw [card_filter]; push_cast
    refine per.sum_le' ha (fun x => by split_ifs <;> norm_num) subset_rfl ?_ (by positivity)
    have e1 : (((L - 1 - y) / t : ℤ) : ℝ) ≤ ((L : ℝ) - 1 - y) / t := by
      rw [le_div_iff₀ ht']
      have := Int.ediv_mul_le ((L : ℤ) - 1 - y) tz.ne'
      exact_mod_cast this
    have e2 : ((y / t : ℤ) : ℝ) ≤ (y : ℝ) / t := by
      rw [le_div_iff₀ ht']
      have := Int.ediv_mul_le y tz.ne'
      exact_mod_cast this
    push_cast
    have e3 : ((L : ℝ) - 1 - y) / t + (y : ℝ) / t = L / t - 1 / t := by field_simp; ring
    have e4 : (0 : ℝ) ≤ 1 / t := by positivity
    linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_const, Int.card_Ico, nsmul_eq_mul]
  simp

end Lax219221Proofs
