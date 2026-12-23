import Lax219221.HoleNumbers
import Lax219221.LatticePolygons
import Lax219221.OneLineHoles
import Lax219221.PointSets
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.LimTwo
import Lax219221Proofs.YCount
import Lax219221Proofs.AvgSig

/-!
# Counting the seven classes of holes

For every class of `cover` the first coordinates (and some discrete data) are treated as an index,
and the second coordinates are counted by `y_count` and `y_count_one`.
-/

namespace Lax219221Proofs

open Lax219221.LatticePolygons Lax219221.OneLineHoles Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.HoleNumbers (h)
open Lax219221.PointSets (Plane)
open Lax219221.PowersOfTwo (B)
open Finset

theorem card_param {α β γ : Type*} (F : Finset γ) (I : Finset α) (R : α → β → γ → Prop) (B : α → ℝ)
    (h : ∀ S ∈ F, ∃ i ∈ I, ∃ t, R i t S) (hR : ∀ i t S S', R i t S → R i t S' → S = S')
    (hB : ∀ i ∈ I, ∀ T : Finset β, (∀ t ∈ T, ∃ S, R i t S) → (T.card : ℝ) ≤ B i) :
    (F.card : ℝ) ≤ ∑ i ∈ I, B i := by
  classical
  rcases isEmpty_or_nonempty γ with he | ⟨⟨S₀⟩⟩
  · have hF : F = ∅ := eq_empty_of_isEmpty F
    rw [hF, card_empty, Nat.cast_zero]
    exact sum_nonneg fun i hi => le_trans (Nat.cast_nonneg _) (hB i hi ∅ (by simp))
  rcases F.eq_empty_or_nonempty with rfl | ⟨S₁, hS₁⟩
  · rw [card_empty, Nat.cast_zero]
    exact sum_nonneg fun i hi => le_trans (Nat.cast_nonneg _) (hB i hi ∅ (by simp))
  obtain ⟨i₀, -, t₀, -⟩ := h S₁ hS₁
  haveI : Nonempty α := ⟨i₀⟩
  haveI : Nonempty β := ⟨t₀⟩
  choose! g hg f hf using h
  rw [card_eq_sum_card_fiberwise (f := g) (t := I) fun S hS => mem_coe.2 (hg S (mem_coe.1 hS))]
  push_cast
  refine sum_le_sum fun i hi => ?_
  have inj : Set.InjOn f ((F.filter fun S => g S = i : Finset γ) : Set γ) := by
    intro S hS S' hS' e
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hS)
    obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hS')
    have a := hf S h1
    have b := hf S' h3
    rw [h2] at a
    rw [h4, ← e] at b
    exact hR _ _ _ _ a b
  rw [← card_image_of_injOn inj]
  refine hB i hi _ fun t ht => ?_
  obtain ⟨S, hS, rfl⟩ := mem_image.1 ht
  obtain ⟨h1, h2⟩ := mem_filter.1 hS
  exact ⟨S, h2 ▸ hf S h1⟩

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane} {k : ℕ} {F : Finset (Finset (ℤ × ℤ))}

open Classical in
/-- The holes with `k` vertices of a function on `{0, …, t}`. -/
noncomputable def hk (κ : Kind) (σ : Signature) (t k : ℕ) : Finset (Finset ℤ) :=
  (holes (fn κ σ (1 / (12 * ((t : ℤ) : ℝ) + 2))) t).filter fun H => H.card = k

theorem card_hk (r : ℕ) (n x : ℤ) (t : ℕ) (ht : 0 < t) (hk3 : 2 ≤ k) :
    ((hk (Kind.next^[r] .F) (τ.restrict x r n) t k).card : ℝ) = pr τ t (k - 2) r n x := by
  have h := card_holes_P (agree_fn (Kind.next^[r] .F) (τ.restrict x r n) (t := (t : ℤ))
    (by exact_mod_cast ht)) (by exact_mod_cast ht) (k - 2)
  rw [show k - 2 + 2 = k by omega] at h
  have h' := congrArg (fun x : ℚ => (x : ℝ)) h
  unfold hk pr
  rw [← h']
  push_cast
  congr!

/-! ### One line -/

theorem line_bound (hp : Pert K L τ τ' π) (hk3 : 3 ≤ k)
    (h : ∀ S ∈ F, S.card = k ∧ Hl K L π S ∧
      ∃ A v t H, 0 < v.1 ∧ Int.gcd v.1 v.2 = 1 ∧ OnLine S A v t H) :
    (F.card : ℝ) ≤ ∑ t ∈ Ico 2 K, ∑ i ∈ range (K / t), ∑ x ∈ range (K - t * (i + 1)),
      pr τ t (k - 2) (vr (i + 1)) (vn (i + 1)) x *
        (L * ((L / t + 1 + ((i + 1 : ℕ) : ℝ)) * (((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ)))) := by
  classical
  have key := card_param F
    ((Ico 2 K).sigma fun t => (range (K / t)).sigma fun i => (range (K - t * (i + 1))).sigma
      fun x => hk (Kind.next^[vr (i + 1)] .F) (τ.restrict x (vr (i + 1)) (vn (i + 1))) t k)
    (fun i (q : ℤ × ℤ) S => S = i.2.2.2.image (ln (i.2.2.1, q.1) ((i.2.1 + 1 : ℕ), q.2)) ∧
      (0 ≤ q.1 ∧ q.1 < L) ∧ (0 ≤ q.1 + i.1 * q.2 ∧ q.1 + i.1 * q.2 < L) ∧
      Int.gcd ((i.2.1 + 1 : ℕ) : ℤ) q.2 = 1)
    (fun i => L * ((L / i.1 + 1 + ((i.2.1 + 1 : ℕ) : ℝ)) *
      (((i.2.1 + 1).totient : ℝ) / ((i.2.1 + 1 : ℕ) : ℝ)))) ?_ ?_ ?_
  · refine key.trans (le_of_eq ?_)
    simp only [sum_sigma]
    refine sum_congr rfl fun t ht => sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    have := (mem_Ico.1 ht).1
    rw [sum_const, nsmul_eq_mul, card_hk _ _ _ _ (by omega) (by omega)]
  · intro S hS
    obtain ⟨hc, hl, ⟨A1, y⟩, ⟨a, b⟩, t, H, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h S hS
    simp only at h1 h2
    have m : ∀ i ∈ H, ln (A1, y) (a, b) i ∈ S := fun i hi => h7 ▸ mem_image_of_mem _ hi
    have g0 := mem_grid.1 (hl.1 (m 0 h4))
    have g1 := mem_grid.1 (hl.1 (m t h5))
    simp only [ln, zero_mul, add_zero] at g0 g1
    have hrow := (hp.row' (A1, y) (v := (a, b)) h1).line hl (t := t) (by exact_mod_cast (by omega : 0 < t))
      h6 h4 h5 m
    lift A1 to ℕ using g0.1.1
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, a = ((i + 1 : ℕ) : ℤ) := ⟨(a - 1).toNat, by omega⟩
    have e : ((A1 + t * (i + 1) : ℕ) : ℤ) < K := by push_cast at g1 ⊢; exact g1.1.2
    have e' : A1 + t * (i + 1) < K := by exact_mod_cast e
    have e2 : t * 1 ≤ t * (i + 1) := Nat.mul_le_mul_left _ (by omega)
    have e3 : t < K := by omega
    have e4 : i + 1 ≤ K / t := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; omega)
    have e5 : A1 < K - t * (i + 1) := by omega
    refine ⟨⟨t, i, A1, H⟩, ?_, (y, b), h7, g0.2, g1.2, h2⟩
    refine mem_sigma.2 ⟨mem_Ico.2 ⟨h3, e3⟩, mem_sigma.2 ⟨mem_range.2 e4, mem_sigma.2
      ⟨mem_range.2 e5, mem_filter.2 ⟨?_, by rw [h8, hc]⟩⟩⟩⟩
    simp only [lk, ls, Int.toNat_natCast] at hrow
    exact hrow
  · rintro i t S S' ⟨h1, -⟩ ⟨h2, -⟩
    rw [h1, h2]
  · rintro ⟨t, i, x, H⟩ hi T hT
    have h2 : 2 ≤ t := (mem_Ico.1 (mem_sigma.1 hi).1).1
    exact y_count_one (a := i + 1) (t := t) (by omega) (by omega) fun q hq =>
      (hT q hq).choose_spec.2

/-! ### Two lines -/

/-- The codes which are possible in a grid with `K` columns. -/
noncomputable def cds (K : ℕ) : Finset (ℕ × ℕ) :=
  (range (K + 1) ×ˢ range (K + 1)).filter fun q => ¬(q.1 ≤ 1 ∧ q.2 ≤ 1)

/-- The number of pairs of chains with the codes `c`, `c'` and with `k` points. -/
def mu (k c c' : ℕ) : ℕ := ((chs c ×ˢ chs c').filter fun q => q.1.card + q.2.card = k).card

theorem code_le {c a : ℕ} (ha : 1 ≤ a) (h : sn c * a < K) : c < K + 1 := by
  cases c with
  | zero => omega
  | succ c =>
    have h1 : sn (c + 1) * 1 ≤ sn (c + 1) * a := Nat.mul_le_mul_left _ ha
    have h2 := Nat.lt_two_pow_self (n := c)
    simp only [sn] at h1 h
    omega

theorem two_bound (hp : Pert K L τ τ' π)
    (h : ∀ S ∈ F, S.card = k ∧ Hl K L π S ∧
      ∃ A v w c c' I J, 0 < v.1 ∧ OnLines S A v w I J ∧ I ∈ chs c ∧ J ∈ chs c' ∧
        Q2 τ c c' (vr v.1.toNat) A.1 (A.1 + w.1) ∧ ¬(c ≤ 1 ∧ c' ≤ 1)) :
    (F.card : ℝ) ≤ ∑ q ∈ cds K, (mu k q.1 q.2 : ℝ) * ∑ e ∈ I2 K q.1 q.2,
      (xc K τ q.1 q.2 e.1 e.2 : ℝ) * (L * (L / (wd q.1 q.2 e.1 e.2).toNat + 1)) := by
  classical
  have key := card_param F
    ((cds K).sigma fun q => (I2 K q.1 q.2).sigma fun e =>
      ((Ico (-min 0 e.2) (K - max ((sn q.1 : ℤ) * e.1) (e.2 + sn q.2 * e.1))).filter fun x =>
        Q2 τ q.1 q.2 (vr e.1) x (x + e.2)).sigma fun _ =>
          (chs q.1 ×ˢ chs q.2).filter fun u => u.1.card + u.2.card = k)
    (fun i (t : ℤ × ℤ × ℤ) S => S = i.2.2.2.1.image (ln (i.2.2.1, t.1) (i.2.1.1, t.2.1)) ∪
        i.2.2.2.2.image (ln ((i.2.2.1, t.1) + (i.2.1.2, t.2.2)) (i.2.1.1, t.2.1)) ∧
      (i.2.1.1 : ℤ) * t.2.2 - t.2.1 * i.2.1.2 = 1 ∧
      ((0 ≤ t.1 ∧ t.1 < L) ∧ (0 ≤ t.1 + sn i.1.1 * t.2.1 ∧ t.1 + sn i.1.1 * t.2.1 < L)) ∧
      ((0 ≤ t.1 + t.2.2 ∧ t.1 + t.2.2 < L) ∧
        (0 ≤ t.1 + t.2.2 + sn i.1.2 * t.2.1 ∧ t.1 + t.2.2 + sn i.1.2 * t.2.1 < L)))
    (fun i => L * (L / (wd i.1.1 i.1.2 i.2.1.1 i.2.1.2).toNat + 1)) ?_ ?_ ?_
  · refine key.trans (le_of_eq ?_)
    simp only [sum_sigma]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [sum_const, nsmul_eq_mul]
    unfold xc mu
    ring
  · intro S hS
    obtain ⟨hc, hl, ⟨x, y⟩, ⟨a, b⟩, ⟨a', b'⟩, c, c', I, J, h1, ⟨h2, h3, h4⟩, h5, h6, h7, h8⟩ := h S hS
    simp only at h1 h7
    simp only [det] at h2
    obtain ⟨i0, i1, -, -⟩ := chs_mem h5
    obtain ⟨j0, j1, -, -⟩ := chs_mem h6
    rw [sp_eq] at i1 j1
    have mI : ∀ i ∈ I, ln (x, y) (a, b) i ∈ S := fun i hi =>
      h3 ▸ mem_union_left _ (mem_image_of_mem _ hi)
    have mJ : ∀ i ∈ J, ln ((x, y) + (a', b')) (a, b) i ∈ S := fun i hi =>
      h3 ▸ mem_union_right _ (mem_image_of_mem _ hi)
    have g0 := mem_grid.1 (hl.1 (mI _ i0))
    have g1 := mem_grid.1 (hl.1 (mI _ i1))
    have g2 := mem_grid.1 (hl.1 (mJ _ j0))
    have g3 := mem_grid.1 (hl.1 (mJ _ j1))
    simp only [ln, Prod.mk_add_mk, zero_mul, add_zero] at g0 g1 g2 g3
    lift a to ℕ using h1.le
    have ha : 1 ≤ a := by exact_mod_cast h1
    simp only [Int.toNat_natCast] at h7
    have w1 : wd c c' a a' < K := by unfold wd; omega
    have w2 := wd_ge c c' a a'
    have w3 : ((sn c * a : ℕ) : ℤ) ≤ (max (sn c) (sn c') * a : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_right _ (le_max_left _ _)
    have w4 : ((sn c' * a : ℕ) : ℤ) ≤ (max (sn c) (sn c') * a : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_right _ (le_max_right _ _)
    have c1 := code_le (K := K) (c := c) ha (by omega)
    have c2 := code_le (K := K) (c := c') ha (by omega)
    have a1 : a ≤ max (sn c) (sn c') * a := by
      have := Nat.mul_le_mul_right a (two_le_max h8); omega
    refine ⟨⟨(c, c'), (a, a'), x, (I, J)⟩, ?_, (y, b, b'), h3, h2, ⟨g0.2, g1.2⟩, ⟨g2.2, g3.2⟩⟩
    refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 c1, mem_range.2 c2⟩, h8⟩,
      mem_sigma.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨ha, by simp only; omega⟩,
        mem_Ioo.2 ⟨by simp only; omega, by simp only; omega⟩⟩, w1, ?_⟩, mem_sigma.2 ⟨mem_filter.2
          ⟨mem_Ico.2 ⟨by simp only; omega, by simp only; omega⟩, h7⟩,
          mem_filter.2 ⟨mem_product.2 ⟨h5, h6⟩, by rw [h4, hc]⟩⟩⟩⟩
    exact Int.isCoprime_iff_gcd_eq_one.1 ⟨b', -b, by linear_combination h2⟩
  · rintro i t S S' ⟨h1, -⟩ ⟨h2, -⟩
    rw [h1, h2]
  · rintro ⟨⟨c, c'⟩, ⟨a, a'⟩, x, I, J⟩ hi T hT
    obtain ⟨m1, m2⟩ := mem_sigma.1 hi
    have h8 := (mem_filter.1 m1).2
    obtain ⟨-, -, -, m3, -, m4⟩ := I2_width h8 (mem_sigma.1 m2).1
    simp only at m3 m4 hT ⊢
    have hT' := fun t ht => (hT t ht).choose_spec.2
    rcases lt_or_ge a' 0 with hs | hs <;>
      rcases le_total ((a' : ℤ) + sn c' * a) (sn c * a) with hr | hr
    · refine y_count (α := sn c) (β := -1) (γ := 0) (δ := 1) ?_ m3 (fun t ht => (hT' t ht).1)
        (fun t ht => ?_) fun t ht => ?_
      · rw [m4]; unfold wd; rw [max_eq_left hr, min_eq_right hs.le]; ring
      · have := (hT' t ht).2.2.1; constructor <;> linarith
      · have := (hT' t ht).2.1.2; constructor <;> linarith
    · refine y_count (α := sn c') (β := 0) (γ := 0) (δ := 1) ?_ m3 (fun t ht => (hT' t ht).1)
        (fun t ht => ?_) fun t ht => ?_
      · rw [m4]; unfold wd; rw [max_eq_right hr, min_eq_right hs.le]; ring
      · have := (hT' t ht).2.2.1; constructor <;> linarith
      · have := (hT' t ht).2.2.2; constructor <;> linarith
    · refine y_count (α := sn c) (β := 0) (γ := 0) (δ := 0) ?_ m3 (fun t ht => (hT' t ht).1)
        (fun t ht => ?_) fun t ht => ?_
      · rw [m4]; unfold wd; rw [max_eq_left hr, min_eq_left hs]; ring
      · have := (hT' t ht).2.1.1; constructor <;> linarith
      · have := (hT' t ht).2.1.2; constructor <;> linarith
    · refine y_count (α := sn c') (β := 1) (γ := 0) (δ := 0) ?_ m3 (fun t ht => (hT' t ht).1)
        (fun t ht => ?_) fun t ht => ?_
      · rw [m4]; unfold wd; rw [max_eq_right hr, min_eq_left hs]; ring
      · have := (hT' t ht).2.1.1; constructor <;> linarith
      · have := (hT' t ht).2.2.2; constructor <;> linarith

end Lax219221Proofs
