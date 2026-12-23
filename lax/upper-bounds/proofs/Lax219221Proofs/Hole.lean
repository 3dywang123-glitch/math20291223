import Lax219221.OneLineHoles
import Lax219221.Position
import Lax219221.Signatures
import Lax219221Proofs.Real
import Lax219221Proofs.Even
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Convex.Combination
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Holes on one line (Section 4, equation (12))

The points `(i, f i)`, `0 ≤ i ≤ t`, in the real plane. Their holes which contain both the first
and the last point correspond to the pairs of an upper and a lower chain.
-/

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
open Finset Polynomial

theorem lin (m : ℝ) : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - m * q.1 :=
  ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩

/-- A point above all pairs is not in the convex hull. -/
theorem not_mem_of_above {f : ℤ → ℝ} {Q : Finset ℤ} {k : ℤ} (hk : k ∉ Q)
    (h : ∀ a ∈ Q, ∀ b ∈ Q, a < k → k < b → RAbove f a k b) :
    pt f k ∉ convexHull ℝ (pt f '' (Q : Set ℤ)) := by
  classical
  -- a line through the point which has all other points below it
  obtain ⟨m, h1, h2⟩ := Order.exists_between_finsets
    (lo := (Q.filter fun b => k < b).image fun b => (f b - f k) / ((b : ℝ) - k))
    (hi := (Q.filter fun a => a < k).image fun a => (f k - f a) / ((k : ℝ) - a)) (by
      intro x hx y hy
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
      obtain ⟨hb, hb'⟩ := mem_filter.1 hb
      obtain ⟨ha, ha'⟩ := mem_filter.1 ha
      have h0 := h a ha b hb ha' hb'
      have e1 : (a : ℝ) < k := by exact_mod_cast ha'
      have e2 : (k : ℝ) < b := by exact_mod_cast hb'
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      unfold RAbove at h0; nlinarith)
  have hs : pt f '' (Q : Set ℤ) ⊆ {q : ℝ × ℝ | q.2 - m * q.1 < f k - m * k} := by
    rintro _ ⟨a, ha, rfl⟩
    have ha : a ∈ Q := ha
    simp only [pt, Set.mem_setOf_eq]
    rcases lt_trichotomy a k with h0 | h0 | h0
    · have := h2 _ (mem_image_of_mem _ (mem_filter.2 ⟨ha, h0⟩))
      have e1 : (a : ℝ) < k := by exact_mod_cast h0
      rw [lt_div_iff₀ (by linarith)] at this; linarith
    · exact absurd (h0 ▸ ha) hk
    · have := h1 _ (mem_image_of_mem _ (mem_filter.2 ⟨ha, h0⟩))
      have e1 : (k : ℝ) < a := by exact_mod_cast h0
      rw [div_lt_iff₀ (by linarith)] at this; linarith
  intro h'
  have := convexHull_min hs (convex_halfSpace_lt (lin m) _) h'
  simp [pt] at this

/-- A point below all pairs is not in the convex hull. -/
theorem not_mem_of_below {f : ℤ → ℝ} {Q : Finset ℤ} {k : ℤ} (hk : k ∉ Q)
    (h : ∀ a ∈ Q, ∀ b ∈ Q, a < k → k < b → RBelow f a k b) :
    pt f k ∉ convexHull ℝ (pt f '' (Q : Set ℤ)) := by
  have h1 := not_mem_of_above (f := fun i => -f i) hk fun a ha b hb h1 h2 => by
    have := h a ha b hb h1 h2
    unfold RAbove; unfold RBelow at this; linarith
  intro h2
  apply h1
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap LinearMap.id (-LinearMap.id)
  have h3 := Set.mem_image_of_mem L h2
  rw [LinearMap.image_convexHull, Set.image_image] at h3
  exact h3

/-- The point of the segment over `k`. -/
theorem seg_mem {f : ℤ → ℝ} {s : Set ℤ} {a b k : ℤ} (ha : a ∈ s) (hb : b ∈ s) (h1 : a < k)
    (h2 : k < b) : ((k : ℝ), (f a * ((b : ℝ) - k) + f b * ((k : ℝ) - a)) / ((b : ℝ) - a)) ∈
      convexHull ℝ (pt f '' s) := by
  have e1 : (a : ℝ) < k := by exact_mod_cast h1
  have e2 : (k : ℝ) < b := by exact_mod_cast h2
  have e3 : (0 : ℝ) < b - a := by linarith
  have := convex_convexHull ℝ (pt f '' s) (subset_convexHull ℝ _ (Set.mem_image_of_mem _ ha))
    (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hb))
    (a := ((b : ℝ) - k) / (b - a)) (b := ((k : ℝ) - a) / (b - a))
    (div_nonneg (by linarith) e3.le) (div_nonneg (by linarith) e3.le) (by field_simp; ring)
  convert this using 1
  ext
  · simp [pt]; field_simp; ring
  · simp [pt]; field_simp

/-- A point which is neither above all pairs nor below all pairs lies in the convex hull. -/
theorem mem_hull {f : ℤ → ℝ} {s : Set ℤ} {a b c d k : ℤ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (h1 : a < k) (h2 : k < b) (h3 : c < k) (h4 : k < d)
    (h5 : RAbove f a k b) (h6 : RBelow f c k d) : pt f k ∈ convexHull ℝ (pt f '' s) := by
  have p1 := seg_mem (f := f) ha hb h1 h2
  have p2 := seg_mem (f := f) hc hd h3 h4
  have e1 : (0 : ℝ) < b - a := by
    have : (a : ℝ) < b := by exact_mod_cast h1.trans h2
    linarith
  have e2 : (0 : ℝ) < d - c := by
    have : (c : ℝ) < d := by exact_mod_cast h3.trans h4
    linarith
  have l1 := (div_lt_iff₀ e1).2 h5
  have l2 := (lt_div_iff₀ e2).2 h6
  generalize (f a * ((b : ℝ) - k) + f b * ((k : ℝ) - a)) / ((b : ℝ) - a) = u at *
  generalize (f c * ((d : ℝ) - k) + f d * ((k : ℝ) - c)) / ((d : ℝ) - c) = v at *
  have e3 : 0 < v - u := by linarith
  have := convex_convexHull ℝ (pt f '' s) p1 p2 (a := (v - f k) / (v - u))
    (b := (f k - u) / (v - u)) (div_nonneg (by linarith) e3.le) (div_nonneg (by linarith) e3.le)
    (by field_simp; ring)
  convert this using 1
  ext
  · simp [pt]; field_simp; ring
  · simp [pt]; field_simp; ring

variable {K : Kind} {τ : Signature} {f : ℤ → ℝ} {t : ℤ}

/-- Holes in terms of "above" and "below". -/
theorem isHole_iff (hf : Agree K τ f t) {H : Finset ℤ} (hH : H ⊆ Icc 0 t) (h0 : 0 ∈ H)
    (h1 : t ∈ H) : IsHole f t H ↔ ∀ k, 0 < k → k < t →
      (Above K τ 0 k t → ∀ a ∈ H, ∀ b ∈ H, a < k → k < b → Above K τ a k b) ∧
      (Below K τ 0 k t → ∀ a ∈ H, ∀ b ∈ H, a < k → k < b → Below K τ a k b) := by
  have bd : ∀ a ∈ H, 0 ≤ a ∧ a ≤ t := fun a ha => mem_Icc.1 (hH ha)
  constructor
  · rintro ⟨-, h⟩ k hk hk'
    have hn := h k (mem_Icc.2 ⟨hk.le, hk'.le⟩)
    have m : ∀ a ∈ H, a ≠ k → a ∈ ((H.erase k : Finset ℤ) : Set ℤ) := fun a ha h =>
      mem_coe.2 (mem_erase.2 ⟨h, ha⟩)
    refine ⟨fun h2 a ha b hb h3 h4 => ?_, fun h2 a ha b hb h3 h4 => ?_⟩
    · refine (above_or_below K τ h3 h4).resolve_right fun h5 => hn ?_
      exact mem_hull (m 0 h0 hk.ne) (m t h1 hk'.ne') (m a ha h3.ne) (m b hb h4.ne') hk hk' h3 h4
        ((hf 0 k t le_rfl hk hk' le_rfl).1.2 h2) ((hf a k b (bd a ha).1 h3 h4 (bd b hb).2).2.2 h5)
    · refine (above_or_below K τ h3 h4).resolve_left fun h5 => hn ?_
      exact mem_hull (m a ha h3.ne) (m b hb h4.ne') (m 0 h0 hk.ne) (m t h1 hk'.ne') h3 h4 hk hk'
        ((hf a k b (bd a ha).1 h3 h4 (bd b hb).2).1.2 h5) ((hf 0 k t le_rfl hk hk' le_rfl).2.2 h2)
  · refine fun h => ⟨hH, fun k hk => ?_⟩
    obtain ⟨hk, hk'⟩ := mem_Icc.1 hk
    have m : ∀ a ∈ H.erase k, a ∈ H := fun a ha => (mem_erase.1 ha).2
    rcases hk.eq_or_lt with rfl | hk
    · exact not_mem_of_above (notMem_erase _ _) fun a ha b _ h3 _ => by
        have := (bd a (m a ha)).1; omega
    rcases hk'.eq_or_lt with rfl | hk'
    · exact not_mem_of_above (notMem_erase _ _) fun a _ b hb _ h4 => by
        have := (bd b (m b hb)).2; omega
    rcases above_or_below K τ hk hk' with h2 | h2
    · exact not_mem_of_above (notMem_erase _ _) fun a ha b hb h3 h4 =>
        (hf a k b (bd a (m a ha)).1 h3 h4 (bd b (m b hb)).2).1.2
          ((h k hk hk').1 h2 a (m a ha) b (m b hb) h3 h4)
    · exact not_mem_of_below (notMem_erase _ _) fun a ha b hb h3 h4 =>
        (hf a k b (bd a (m a ha)).1 h3 h4 (bd b (m b hb)).2).2.2
          ((h k hk hk').2 h2 a (m a ha) b (m b hb) h3 h4)

/-- The point over `p` lies on or below the line from `(0, f 0)` to `(t, f t)`. -/
def Low (f : ℤ → ℝ) (t p : ℤ) : Prop := f p * t ≤ f 0 * ((t : ℝ) - p) + f t * p

/-- If `k` lies above `0 t` and `p`, `q` do not, then `k` lies above `p q`. -/
theorem mix_low {p k q : ℤ} (h1 : p < k) (h2 : k < q) (h0k : 0 < k) (hkt : k < t)
    (hk : RAbove f 0 k t) (hp : Low f t p) (hq : Low f t q) : RAbove f p k q := by
  have P2 : (p : ℝ) < k := by exact_mod_cast h1
  have P3 : (k : ℝ) < q := by exact_mod_cast h2
  have T : (0 : ℝ) < t := by exact_mod_cast h0k.trans hkt
  unfold RAbove at hk ⊢; unfold Low at hp hq
  push_cast at hk
  refine lt_of_mul_lt_mul_left (a := (t : ℝ)) ?_ T.le
  have i1 := mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ q - k by linarith)
  have i2 := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ k - p by linarith)
  have i3 := mul_lt_mul_of_pos_right hk (show (0 : ℝ) < q - p by linarith)
  linarith

/-- If `q` lies above `0 t`, `p` does not, and `k` lies above `0 q`, then `k` lies above `p q`. -/
theorem mix_left {p k q : ℤ} (hp0 : 0 ≤ p) (h1 : p < k) (h2 : k < q) (hqt : q < t)
    (hk : RAbove f 0 k q) (hp : Low f t p) (hq : RAbove f 0 q t) : RAbove f p k q := by
  have P1 : (0 : ℝ) ≤ p := by exact_mod_cast hp0
  have P2 : (p : ℝ) < k := by exact_mod_cast h1
  have P3 : (k : ℝ) < q := by exact_mod_cast h2
  have P4 : (q : ℝ) < t := by exact_mod_cast hqt
  have T : (0 : ℝ) < t := by linarith
  have Q : (0 : ℝ) < q := by linarith
  unfold RAbove at hk hq ⊢; unfold Low at hp
  push_cast at hk hq
  have c : f p * q ≤ f 0 * ((q : ℝ) - p) + f q * p := by
    refine le_of_mul_le_mul_left (a := (t : ℝ)) ?_ T
    have i1 := mul_le_mul_of_nonneg_right hp Q.le
    have i2 := mul_le_mul_of_nonneg_right hq.le P1
    linarith
  refine lt_of_mul_lt_mul_left (a := (q : ℝ)) ?_ Q.le
  have i1 := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ q - k by linarith)
  have i3 := mul_lt_mul_of_pos_right hk (show (0 : ℝ) < q - p by linarith)
  linarith

/-- If `p` lies above `0 t`, `q` does not, and `k` lies above `p t`, then `k` lies above `p q`. -/
theorem mix_right {p k q : ℤ} (hp0 : 0 < p) (h1 : p < k) (h2 : k < q) (hqt : q ≤ t)
    (hk : RAbove f p k t) (hp : RAbove f 0 p t) (hq : Low f t q) : RAbove f p k q := by
  have P1 : (0 : ℝ) < p := by exact_mod_cast hp0
  have P2 : (p : ℝ) < k := by exact_mod_cast h1
  have P3 : (k : ℝ) < q := by exact_mod_cast h2
  have P4 : (q : ℝ) ≤ t := by exact_mod_cast hqt
  have T : (0 : ℝ) < t := by linarith
  have Q : (0 : ℝ) < t - p := by linarith
  unfold RAbove at hk hp ⊢; unfold Low at hq
  push_cast at hp
  have c : f q * ((t : ℝ) - p) ≤ f p * (t - q) + f t * (q - p) := by
    refine le_of_mul_le_mul_left (a := (t : ℝ)) ?_ T
    have i1 := mul_le_mul_of_nonneg_right hq Q.le
    have i2 := mul_le_mul_of_nonneg_right hp.le (show (0 : ℝ) ≤ t - q by linarith)
    linarith
  refine lt_of_mul_lt_mul_left (a := (t : ℝ) - p) ?_ Q.le
  have i1 := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ k - p by linarith)
  have i3 := mul_lt_mul_of_pos_right hk (show (0 : ℝ) < q - p by linarith)
  linarith

open Classical in
/-- The interior vertices above `0 t`. -/
noncomputable def upPart (K : Kind) (τ : Signature) (t : ℤ) (H : Finset ℤ) : Finset ℤ :=
  H.filter fun k => 0 < k ∧ k < t ∧ Above K τ 0 k t

theorem mem_upPart {H : Finset ℤ} {k : ℤ} :
    k ∈ upPart K τ t H ↔ k ∈ H ∧ 0 < k ∧ k < t ∧ Above K τ 0 k t := by
  classical
  rw [upPart, mem_filter]

/-- The upper half of the description of the holes. -/
theorem upper_iff (hf : Agree K τ f t) {H : Finset ℤ} (hH : H ⊆ Icc 0 t) (h0 : 0 ∈ H)
    (h1 : t ∈ H) : (∀ k, 0 < k → k < t → Above K τ 0 k t →
      ∀ a ∈ H, ∀ b ∈ H, a < k → k < b → Above K τ a k b) ↔
    UpperChain K τ t (upPart K τ t H) := by
  have bd : ∀ a ∈ H, 0 ≤ a ∧ a ≤ t := fun a ha => mem_Icc.1 (hH ha)
  constructor
  · intro h
    refine ⟨fun k hk => (mem_upPart.1 hk).2, fun k hk hk' h2 a ha b hb h3 h4 => ?_⟩
    have m : ∀ a ∈ insert 0 (insert t (upPart K τ t H)), a ∈ H := fun a ha => by
      rcases mem_insert.1 ha with rfl | ha
      · exact h0
      rcases mem_insert.1 ha with rfl | ha
      · exact h1
      exact (mem_upPart.1 ha).1
    exact h k hk hk' h2 a (m a ha) b (m b hb) h3 h4
  · rintro ⟨-, h⟩ k hk hk' h2 a ha b hb h3 h4
    have low : ∀ a ∈ H, a ∈ upPart K τ t H ∨ Low f t a := by
      intro a ha
      obtain ⟨b1, b2⟩ := bd a ha
      rcases b1.eq_or_lt with rfl | b1
      · right; simp [Low]
      rcases b2.eq_or_lt with rfl | b2
      · right; simp [Low]
      rcases above_or_below K τ b1 b2 with h | h
      · exact Or.inl (mem_upPart.2 ⟨ha, b1, b2, h⟩)
      · right
        have := (hf 0 a t le_rfl b1 b2 le_rfl).2.2 h
        unfold RBelow at this; unfold Low; push_cast at this; linarith
    have r : ∀ a, a ∈ upPart K τ t H → 0 < a ∧ a < t ∧ RAbove f 0 a t := fun a ha => by
      obtain ⟨-, b1, b2, b3⟩ := mem_upPart.1 ha
      exact ⟨b1, b2, (hf 0 a t le_rfl b1 b2 le_rfl).1.2 b3⟩
    have ma : ∀ a ∈ upPart K τ t H, a ∈ insert 0 (insert t (upPart K τ t H)) := fun a ha => by simp [ha]
    have m0 : 0 ∈ insert 0 (insert t (upPart K τ t H)) := by simp
    have mt : t ∈ insert 0 (insert t (upPart K τ t H)) := by simp
    refine (hf a k b (bd a ha).1 h3 h4 (bd b hb).2).1.1 ?_
    rcases low a ha with la | la <;> rcases low b hb with lb | lb
    · exact (hf a k b (bd a ha).1 h3 h4 (bd b hb).2).1.2 (h k hk hk' h2 a (ma a la) b (ma b lb) h3 h4)
    · exact mix_right (r a la).1 h3 h4 (bd b hb).2
        ((hf a k t (bd a ha).1 h3 hk' le_rfl).1.2 (h k hk hk' h2 a (ma a la) t mt h3 hk')) (r a la).2.2 lb
    · exact mix_left (bd a ha).1 h3 h4 (r b lb).2.1
        ((hf 0 k b le_rfl hk h4 (bd b hb).2).1.2 (h k hk hk' h2 0 m0 b (ma b lb) hk h4)) la (r b lb).2.2
    · exact mix_low h3 h4 hk hk' ((hf 0 k t le_rfl hk hk' le_rfl).1.2 h2) la lb

theorem Agree.neg (hf : Agree K τ f t) : Agree K τ.neg (fun i => -f i) t := by
  intro i k j h1 h2 h3 h4
  obtain ⟨a, b⟩ := hf i k j h1 h2 h3 h4
  have e1 : RAbove (fun i => -f i) i k j ↔ RBelow f i k j := by
    unfold RAbove RBelow; constructor <;> intro h <;> linarith
  have e2 : RBelow (fun i => -f i) i k j ↔ RAbove f i k j := by
    unfold RAbove RBelow; constructor <;> intro h <;> linarith
  rw [e1, e2, above_neg, below_neg]
  exact ⟨b, a⟩

end Lax219221Proofs

namespace Lax219221.OneLineHoles.Agree
export Lax219221Proofs.Agree (neg)
end Lax219221.OneLineHoles.Agree

namespace Lax219221Proofs

open Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
open Finset Polynomial

variable {K : Kind} {τ : Signature} {f : ℤ → ℝ} {t : ℤ}

/-- A set which contains `0` and `t` is a hole if and only if its upper part is an upper chain
and its lower part is a lower chain. -/
theorem isHole_iff_chains (hf : Agree K τ f t) {H : Finset ℤ} (hH : H ⊆ Icc 0 t) (h0 : 0 ∈ H)
    (h1 : t ∈ H) : IsHole f t H ↔
      UpperChain K τ t (upPart K τ t H) ∧ UpperChain K τ.neg t (upPart K τ.neg t H) := by
  rw [isHole_iff hf hH h0 h1, ← upper_iff hf hH h0 h1, ← upper_iff hf.neg hH h0 h1]
  simp only [above_neg]
  exact ⟨fun h => ⟨fun k a b => (h k a b).1, fun k a b => (h k a b).2⟩,
    fun h k a b => ⟨h.1 k a b, h.2 k a b⟩⟩

/-- Equation (12): the holes with first point `0` and last point `t`, counted by the number of
their vertices, are described by `U_t L_t`. -/
theorem holes_sum (hf : Agree K τ f t) (ht : 0 < t) :
    ∑ H ∈ holes f t, (X : ℚ[X]) ^ H.card = X ^ 2 * (U K τ t * L K τ t) := by
  classical
  rw [U, L, U, sum_mul_sum, ← sum_product', mul_sum]
  have dis : ∀ {S T : Finset ℤ}, UpperChain K τ t S → UpperChain K τ.neg t T → Disjoint S T := by
    intro S T hS hT
    rw [disjoint_left]
    intro k h1 h2
    exact (hS.1 k h1).2.2.asymm ((above_neg K τ).1 (hT.1 k h2).2.2)
  have up : ∀ {S T : Finset ℤ}, UpperChain K τ t S → UpperChain K τ.neg t T →
      upPart K τ t (insert 0 (insert t (S ∪ T))) = S ∧
      upPart K τ.neg t (insert 0 (insert t (S ∪ T))) = T := by
    intro S T hS hT
    constructor
    · ext k; rw [mem_upPart]; simp only [mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | rfl | h | h, a, b, c⟩
        · omega
        · omega
        · exact h
        · exact (c.asymm ((above_neg K τ).1 (hT.1 k h).2.2)).elim
      · exact fun h => ⟨by tauto, hS.1 k h⟩
    · ext k; rw [mem_upPart]; simp only [mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | rfl | h | h, a, b, c⟩
        · omega
        · omega
        · exact ((hS.1 k h).2.2.asymm ((above_neg K τ).1 c)).elim
        · exact h
      · exact fun h => ⟨by tauto, hT.1 k h⟩
  symm
  refine sum_bij' (fun x _ => insert 0 (insert t (x.1 ∪ x.2)))
    (fun H _ => (upPart K τ t H, upPart K τ.neg t H)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, T⟩ hx
    obtain ⟨hS, hT⟩ := mem_product.1 hx
    rw [mem_upChains] at hS hT
    have hH : insert 0 (insert t (S ∪ T)) ⊆ Icc 0 t := by
      intro k hk
      simp only [mem_insert, mem_union] at hk
      rw [mem_Icc]
      rcases hk with rfl | rfl | h | h
      · omega
      · omega
      · have := hS.1 k h; omega
      · have := hT.1 k h; omega
    rw [holes, mem_filter, mem_powerset, isHole_iff_chains hf hH (by simp) (by simp),
      (up hS hT).1, (up hS hT).2]
    exact ⟨hH, by simp, by simp, hS, hT⟩
  · intro H hH
    rw [holes, mem_filter, mem_powerset] at hH
    obtain ⟨h, h0, h1, h2⟩ := hH
    rw [mem_product, mem_upChains, mem_upChains]
    exact (isHole_iff_chains hf h h0 h1).1 h2
  · rintro ⟨S, T⟩ hx
    obtain ⟨hS, hT⟩ := mem_product.1 hx
    rw [mem_upChains] at hS hT
    exact Prod.ext (up hS hT).1 (up hS hT).2
  · intro H hH
    rw [holes, mem_filter, mem_powerset] at hH
    obtain ⟨h, h0, h1, -⟩ := hH
    ext k
    simp only [mem_insert, mem_union, mem_upPart, above_neg]
    constructor
    · rintro (rfl | rfl | h | h)
      · exact h0
      · exact h1
      · exact h.1
      · exact h.1
    · intro hk
      have := mem_Icc.1 (h hk)
      by_cases e0 : k = 0
      · exact Or.inl e0
      by_cases e1 : k = t
      · exact Or.inr (Or.inl e1)
      have := above_or_below K τ (show 0 < k by omega) (show k < t by omega)
      have a1 : 0 < k := by omega
      have a2 : k < t := by omega
      tauto
  · rintro ⟨S, T⟩ hx
    obtain ⟨hS, hT⟩ := mem_product.1 hx
    rw [mem_upChains] at hS hT
    have n1 : t ∉ S ∪ T := by
      rw [mem_union]; rintro (h | h)
      · have := hS.1 t h; omega
      · have := hT.1 t h; omega
    have n2 : (0 : ℤ) ∉ insert t (S ∪ T) := by
      rw [mem_insert, mem_union]; rintro (h | h | h)
      · omega
      · have := hS.1 0 h; omega
      · have := hT.1 0 h; omega
    dsimp only
    rw [card_insert_of_notMem n2, card_insert_of_notMem n1, card_union_of_disjoint (dis hS hT)]
    ring

/--
---
conclusion: Lax219221.OneLineHoles.card_holes
---
A set $H$ with the first element $0$ and the last element $t$ is a hole if and only if its elements above $0t$ form an upper chain
and its elements below $0t$ form a lower chain. This gives a bijection between the holes and the pairs of an upper and a lower chain.
-/
theorem card_holes_proof (hf : Agree K τ f t) (ht : 0 < t) (k : ℕ) :
    (((holes f t).filter fun H => H.card = k + 2).card : ℚ) = (U K τ t * L K τ t).coeff k := by
  change _ = (P K τ t).coeff k
  have := congrArg (fun p => p.coeff (k + 2)) (holes_sum hf ht)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at this
  rw [mul_comm, Polynomial.coeff_mul_X_pow] at this
  rw [P, ← this, card_filter]
  push_cast
  exact sum_congr rfl fun H _ => if_congr eq_comm rfl rfl

/-- The number of holes with the first element `0` and the last element `t`, in terms of `P`. -/
theorem card_holes_P (hf : Agree K τ f t) (ht : 0 < t) (k : ℕ) :
    (((holes f t).filter fun H => H.card = k + 2).card : ℚ) = (P K τ t).coeff k :=
  Lax219221.OneLineHoles.card_holes hf ht k

end Lax219221Proofs
