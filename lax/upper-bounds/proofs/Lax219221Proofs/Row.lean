import Lax219221.HoleNumbers
import Lax219221.LatticePolygons
import Lax219221.OneLineHoles
import Lax219221.OpenPairs
import Lax219221.PerturbedGrid
import Lax219221.PointSets
import Lax219221.Position
import Lax219221.PowersOfTwo
import Lax219221.Restriction
import Lax219221.Signatures
import Lax219221Proofs.Classify
import Lax219221Proofs.Line

/-!
# From holes of the perturbed grid to sets of lattice points

`Hl K L π S` says that the set `S` of lattice points belongs to a hole of the perturbed grid. `Row` describes
the displaced points of one lattice line, in either direction.
-/

namespace Lax219221Proofs

open Lax219221.LatticePolygons Lax219221.OneLineHoles Lax219221.OpenPairs Lax219221.Position
  Lax219221.Restriction Lax219221.Signatures
open Lax219221.HoleNumbers (h)
open Lax219221.PerturbedGrid (grid cr)
open Lax219221.PointSets (Plane numHoles)
open Lax219221.PowersOfTwo (B)
open Finset

/-- The point `A + i v`. -/
def ln (A v : ℤ × ℤ) (i : ℤ) : ℤ × ℤ := (A.1 + i * v.1, A.2 + i * v.2)

theorem co_ln (A v w : ℤ × ℤ) (i : ℤ) : co A v w i 0 = ln A v i := by
  simp [co, ln]

theorem co_ln' (A v w : ℤ × ℤ) (i : ℤ) : co A v w i 1 = ln (A + w) v i := by
  apply Prod.ext <;> simp only [co, ln, Prod.fst_add, Prod.snd_add] <;> ring

/-- `S` is the set of lattice points which belongs to a hole of the perturbed grid. -/
def Hl (K L : ℕ) (π : ℤ × ℤ → Plane) (S : Finset (ℤ × ℤ)) : Prop :=
  S ⊆ grid K L ∧ ∀ q ∈ grid K L, π q ∉ convexHull ℝ (π '' ((S.erase q : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane} {S : Finset (ℤ × ℤ)}

open Classical in
/-- The family of all these sets with `k` elements. -/
noncomputable def hls (K L : ℕ) (π : ℤ × ℤ → Plane) (k : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (grid K L).powerset.filter fun S => S.card = k ∧ Hl K L π S

theorem mem_hls {k : ℕ} : S ∈ hls K L π k ↔ S.card = k ∧ Hl K L π S := by
  classical
  rw [hls, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h => h.2.1

theorem numHoles_le_of_injOn (hi : Set.InjOn π (grid K L : Set (ℤ × ℤ))) (k : ℕ) :
    numHoles k ((grid K L).image π) ≤ (hls K L π k).card := by
  classical
  unfold numHoles
  refine (card_le_card (t := (hls K L π k).image fun S => S.image π) ?_).trans card_image_le
  intro H hH
  obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hH
  rw [mem_image]
  have e : ((grid K L).filter fun z => π z ∈ H).image π = H := by
    ext p
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨z, ⟨-, hz⟩, rfl⟩; exact hz
    · intro hp
      obtain ⟨z, hz, rfl⟩ := mem_image.1 (h1 hp)
      exact ⟨z, ⟨hz, hp⟩, rfl⟩
  refine ⟨(grid K L).filter fun z => π z ∈ H, mem_hls.2 ⟨?_, filter_subset _ _, ?_⟩, e⟩
  · rw [← h2, ← e, card_image_of_injOn, e]
    exact hi.mono (by exact_mod_cast filter_subset _ _)
  · intro q hq hqc
    have sub : π '' (((((grid K L).filter fun z => π z ∈ H).erase q : Finset (ℤ × ℤ))) : Set (ℤ × ℤ)) ⊆
        (H : Set Plane) \ {π q} := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hzq, hz⟩ := mem_erase.1 (mem_coe.1 hz)
      obtain ⟨hz, hz'⟩ := mem_filter.1 hz
      exact ⟨hz', fun h0 => hzq (hi (mem_coe.2 hz) (mem_coe.2 hq) h0)⟩
    have h5 := convexHull_mono sub hqc
    have h6 := h4 (π q) (mem_image_of_mem _ hq) (convexHull_mono Set.diff_subset h5)
    exact (convexIndependent_set_iff_notMem_convexHull_sdiff (s := (H : Set Plane))).1 h3 (π q) h6 h5

theorem numHoles_le (h : Pert K L τ τ' π) (k : ℕ) :
    numHoles k ((grid K L).image π) ≤ (hls K L π k).card :=
  numHoles_le_of_injOn (fun _ ha _ hb hab => h.inj ha hb hab) k

/-- The grid is convex. -/
theorem grid_comb {A B C q : ℤ × ℤ} {x y z : ℤ} (hA : A ∈ grid K L) (hB : B ∈ grid K L)
    (hC : C ∈ grid K L) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h0 : 0 < x + y + z)
    (h1 : (x + y + z) * q.1 = x * A.1 + y * B.1 + z * C.1)
    (h2 : (x + y + z) * q.2 = x * A.2 + y * B.2 + z * C.2) : q ∈ grid K L := by
  rw [mem_grid] at *
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hA
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hB
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hC
  have key : ∀ {a b c r N : ℤ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a < N → b < N → c < N →
      (x + y + z) * r = x * a + y * b + z * c → 0 ≤ r ∧ r < N := by
    intro a b c r N ha hb hc ha' hb' hc' h
    constructor
    · by_contra hr
      have : (x + y + z) * r < 0 := mul_neg_of_pos_of_neg h0 (by omega)
      nlinarith [mul_nonneg hx ha, mul_nonneg hy hb, mul_nonneg hz hc]
    · by_contra hr
      have : (x + y + z) * N ≤ (x + y + z) * r := mul_le_mul_of_nonneg_left (by omega) h0.le
      have e1 : x * a ≤ x * (N - 1) := mul_le_mul_of_nonneg_left (by omega) hx
      have e2 : y * b ≤ y * (N - 1) := mul_le_mul_of_nonneg_left (by omega) hy
      have e3 : z * c ≤ z * (N - 1) := mul_le_mul_of_nonneg_left (by omega) hz
      nlinarith
  exact ⟨key a1 b1 c1 a2 b2 c2 h1, key a3 b3 c3 a4 b4 c4 h2⟩

theorem ln_mem {A v : ℤ × ℤ} {i k j : ℤ} (h1 : i < k) (h2 : k < j) (hi : ln A v i ∈ grid K L)
    (hj : ln A v j ∈ grid K L) : ln A v k ∈ grid K L := by
  refine grid_comb (x := j - k) (y := k - i) (z := 0) hi hj hj (by omega) (by omega) le_rfl (by omega) ?_ ?_
  · simp only [ln]; ring
  · simp only [ln]; ring

/-- No point of the grid lies strictly inside a triangle of `S`, after the displacement. -/
theorem Hl.no_tri (hS : Hl K L π S) {A B C q : ℤ × ℤ} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    (hq : q ∈ grid K L) (h1 : 0 < cr (π A) (π B) (π q)) (h2 : 0 < cr (π B) (π C) (π q))
    (h3 : 0 < cr (π C) (π A) (π q)) : False := by
  have n1 : A ≠ q := by rintro rfl; simp [cr] at h1
  have n2 : B ≠ q := by rintro rfl; simp [cr, mul_comm] at h1
  have n3 : C ≠ q := by rintro rfl; simp [cr, mul_comm] at h2
  have m : ∀ Z ∈ S, Z ≠ q → π Z ∈ π '' ((S.erase q : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := fun Z hZ h =>
    Set.mem_image_of_mem _ (mem_coe.2 (mem_erase.2 ⟨h, hZ⟩))
  exact hS.2 q hq (mem_tri h1 h2 h3 (m A hA n1) (m B hB n2) (m C hC n3))

theorem Hl.thin (hp : Pert K L τ τ' π) (hS : Hl K L π S) : Thin S where
  tri := by
    intro A hA B hB C hC q h1 h2 h3
    have hq : q ∈ grid K L := by
      refine grid_comb (x := o B C q) (y := o C A q) (z := o A B q) (hS.1 hA) (hS.1 hB) (hS.1 hC)
        h2.le h3.le h1.le (by omega) ?_ ?_ <;> simp only [o] <;> ring
    exact hS.no_tri hA hB hC hq (hp.pos _ (hS.1 hA) _ (hS.1 hB) _ hq h1)
      (hp.pos _ (hS.1 hB) _ (hS.1 hC) _ hq h2) (hp.pos _ (hS.1 hC) _ (hS.1 hA) _ hq h3)
  side := by
    rintro A hA B hB C hC D hD q ⟨v, w, hd, i, s, hi, his, hq, hB'⟩ h1 h2
    have eq : q = ln A v i := by rw [hq, co_ln]
    have eB : B = ln A v s := by rw [hB', co_ln]
    have eA : A = ln A v 0 := by simp [ln]
    have hqG : q ∈ grid K L := by
      rw [eq]
      exact ln_mem hi his (by rw [← eA]; exact hS.1 hA) (by rw [← eB]; exact hS.1 hB)
    have hv : v ≠ 0 := by rintro rfl; simp [det] at hd
    have inj : ∀ {a b : ℤ}, ln A v a = ln A v b → a = b := by
      intro a b h
      simp only [ln, Prod.mk.injEq, add_right_inj] at h
      by_contra hab
      apply hv
      apply Prod.ext
      · exact (mul_right_injective₀ (sub_ne_zero.2 hab) (by simp only [Prod.fst_zero]; linarith [h.1]))
      · exact (mul_right_injective₀ (sub_ne_zero.2 hab) (by simp only [Prod.snd_zero]; linarith [h.2]))
    have n1 : A ≠ B := by rw [eB]; nth_rw 1 [eA]; exact fun h => by have := inj h; omega
    have n2 : A ≠ q := by rw [eq]; nth_rw 1 [eA]; exact fun h => by have := inj h; omega
    have n3 : B ≠ q := by rw [eq, eB]; exact fun h => by have := inj h; omega
    have pos : ∀ {x y z : ℤ}, 0 < x → 0 < y → s * z = x * y → 0 < z := fun hx hy h => by
      have : 0 < s * _ := h ▸ mul_pos hx hy
      exact (pos_iff_pos_of_mul_pos this).1 (hi.trans his)
    rcases lt_or_gt_of_ne (hp.ne_zero (hS.1 hA) (hS.1 hB) hqG n1 n2 n3) with h | h
    · refine hS.no_tri hB hA hD hqG (by rw [cr_swap]; linarith)
        (hp.pos _ (hS.1 hA) _ (hS.1 hD) _ hqG (pos hi h2 ?_))
        (hp.pos _ (hS.1 hD) _ (hS.1 hB) _ hqG (pos (show 0 < s - i by omega) h2 ?_))
      · rw [eq, eB]; simp only [o, ln]; ring
      · rw [eq, eB]; simp only [o, ln]; ring
    · refine hS.no_tri hA hB hC hqG h
        (hp.pos _ (hS.1 hB) _ (hS.1 hC) _ hqG (pos (show 0 < s - i by omega) h1 ?_))
        (hp.pos _ (hS.1 hC) _ (hS.1 hA) _ hqG (pos hi h1 ?_))
      · rw [eq, eB]; simp only [o, ln]; ring
      · rw [eq, eB]; simp only [o, ln]; ring

/-- The displaced points `A + i v` have the orientations of the graph of a function of type `κ`
with the signature `σ`. -/
structure Row (K L : ℕ) (π : ℤ × ℤ → Plane) (A v : ℤ × ℤ) (κ : Kind) (σ : Signature) : Prop where
  above : ∀ i k j, i < k → k < j → ln A v i ∈ grid K L → ln A v j ∈ grid K L → Above κ σ i k j →
    0 < cr (π (ln A v i)) (π (ln A v j)) (π (ln A v k))
  below : ∀ i k j, i < k → k < j → ln A v i ∈ grid K L → ln A v j ∈ grid K L → Below κ σ i k j →
    0 < cr (π (ln A v i)) (π (ln A v k)) (π (ln A v j))
  mono : ∃ c : Fin 2, ∀ i j, i < j → ln A v i ∈ grid K L → ln A v j ∈ grid K L →
    π (ln A v i) c < π (ln A v j) c

/-- Lines which are not vertical. -/
theorem Pert.row (hp : Pert K L τ τ' π) (A : ℤ × ℤ) {v : ℤ × ℤ} {r : ℕ} {n : ℤ} (hn : 0 ≤ n)
    (hv : v.1 = 2 ^ r * (2 * n + 1)) :
    Row K L π A v (Kind.next^[r] .F) (τ.restrict A.1 r n) := by
  have h0 : 0 < v.1 := by rw [hv]; positivity
  have lt : ∀ {i j : ℤ}, i < j → (ln A v i).1 < (ln A v j).1 := fun h => by
    simp only [ln]; nlinarith
  have o0 : ∀ i k j, o (ln A v i) (ln A v k) (ln A v j) = 0 := fun i k j => by
    simp only [o, ln]; ring
  refine ⟨fun i k j h1 h2 hi hj h => ?_, fun i k j h1 h2 hi hj h => ?_, 0, fun i j h hi hj =>
    hp.mono _ hi _ hj (lt h)⟩
  · refine hp.above _ hi _ (ln_mem h1 h2 hi hj) _ hj (o0 _ _ _) (lt h1) (lt h2) ?_
    simp only [ln, hv]; exact (above_line .F τ A.1 r hn i k j).2 h
  · refine hp.below _ hi _ (ln_mem h1 h2 hi hj) _ hj (o0 _ _ _) (lt h1) (lt h2) ?_
    simp only [ln, hv]; exact (below_line .F τ A.1 r hn i k j).2 h

/-- Vertical lines. -/
theorem Pert.col (hp : Pert K L τ τ' π) (A : ℤ × ℤ) :
    Row K L π A (0, 1) .F (τ'.restrict A.2 0 0) := by
  have lt : ∀ {i j : ℤ}, i < j → (ln A (0, 1) i).2 < (ln A (0, 1) j).2 := fun h => by
    simp only [ln]; omega
  have eq : ∀ i j : ℤ, (ln A (0, 1) i).1 = (ln A (0, 1) j).1 := fun i j => by simp [ln]
  refine ⟨fun i k j h1 h2 hi hj h => ?_, fun i k j h1 h2 hi hj h => ?_, 1, fun i j h hi hj =>
    hp.mono' _ hi _ hj (eq _ _) (lt h)⟩
  · refine hp.above' _ hi _ (ln_mem h1 h2 hi hj) _ hj (eq _ _) (eq _ _) (lt h1) (lt h2) ?_
    have := (above_line .F τ' A.2 0 le_rfl i k j).2 h
    simpa [ln] using this
  · refine hp.below' _ hi _ (ln_mem h1 h2 hi hj) _ hj (eq _ _) (eq _ _) (lt h1) (lt h2) ?_
    have := (below_line .F τ' A.2 0 le_rfl i k j).2 h
    simpa [ln] using this

variable {A v C : ℤ × ℤ} {κ : Kind} {σ : Signature}

/-- If `S` has a point to the left of the line, then its points on the line form a cup. -/
theorem Row.up (hR : Row K L π A v κ σ) (hp : Pert K L τ τ' π) (hS : Hl K L π S) {i j : ℤ}
    (hij : i < j) (hi : ln A v i ∈ S) (hj : ln A v j ∈ S) (hC : C ∈ S)
    (h : 0 < v.1 * (C.2 - A.2) - v.2 * (C.1 - A.1)) : OpenUp κ σ i j := by
  intro k h1 h2
  refine (above_or_below κ σ h1 h2).resolve_left fun h3 => ?_
  have hk := ln_mem h1 h2 (hS.1 hi) (hS.1 hj)
  refine hS.no_tri hi hj hC hk (hR.above i k j h1 h2 (hS.1 hi) (hS.1 hj) h3)
    (hp.pos _ (hS.1 hj) _ (hS.1 hC) _ hk ?_) (hp.pos _ (hS.1 hC) _ (hS.1 hi) _ hk ?_)
  · have := mul_pos (show 0 < j - k by omega) h
    simp only [o, ln]; linarith
  · have := mul_pos (show 0 < k - i by omega) h
    simp only [o, ln]; linarith

/-- If `S` has a point to the right of the line, then its points on the line form a cap. -/
theorem Row.down (hR : Row K L π A v κ σ) (hp : Pert K L τ τ' π) (hS : Hl K L π S) {i j : ℤ}
    (hij : i < j) (hi : ln A v i ∈ S) (hj : ln A v j ∈ S) (hC : C ∈ S)
    (h : v.1 * (C.2 - A.2) - v.2 * (C.1 - A.1) < 0) : OpenDown κ σ i j := by
  intro k h1 h2
  refine (above_or_below κ σ h1 h2).resolve_right fun h3 => ?_
  have hk := ln_mem h1 h2 (hS.1 hi) (hS.1 hj)
  have h4 := hR.below i k j h1 h2 (hS.1 hi) (hS.1 hj) h3
  refine hS.no_tri hj hi hC hk (by rw [← cr_rot]; exact h4)
    (hp.pos _ (hS.1 hi) _ (hS.1 hC) _ hk ?_) (hp.pos _ (hS.1 hC) _ (hS.1 hj) _ hk ?_)
  · have := mul_pos (show 0 < k - i by omega) (neg_pos.2 h)
    simp only [o, ln]; linarith
  · have := mul_pos (show 0 < j - k by omega) (neg_pos.2 h)
    simp only [o, ln]; linarith

theorem agree_fn (κ : Kind) (σ : Signature) {t : ℤ} (ht : 0 < t) :
    Agree κ σ (fn κ σ (1 / (12 * (t : ℝ) + 2))) t := by
  intro i k j h1 h2 h3 h4
  have e0 : (0 : ℝ) < t := by exact_mod_cast ht
  have e1 : (0 : ℝ) ≤ i := by exact_mod_cast h1
  have e2 : (j : ℝ) ≤ t := by exact_mod_cast h4
  refine rAbove_iff h2 h3 (by positivity) ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith

/-- The holes whose points lie on one line are those of the graph. -/
theorem Row.line (hR : Row K L π A v κ σ) (hS : Hl K L π S) {t : ℤ} (ht : 0 < t) {H : Finset ℤ}
    (hH : H ⊆ Icc 0 t) (h0 : 0 ∈ H) (h1 : t ∈ H) (hSH : ∀ i ∈ H, ln A v i ∈ S) :
    H ∈ holes (fn κ σ (1 / (12 * (t : ℝ) + 2))) t := by
  classical
  obtain ⟨c, hc⟩ := hR.mono
  rw [holes, mem_filter, mem_powerset]
  refine ⟨hH, h0, h1, (isHole_iff (agree_fn κ σ ht) hH h0 h1).2 fun k hk hk' => ?_⟩
  have hkG := ln_mem hk hk' (hS.1 (hSH 0 h0)) (hS.1 (hSH t h1))
  have inj : ∀ {i j : ℤ}, i < j → ln A v i ∈ grid K L → ln A v j ∈ grid K L → ln A v i ≠ ln A v j := by
    intro i j hij hi hj h
    have := hc i j hij hi hj
    rw [h] at this; exact lt_irrefl _ this
  have ml : ∀ {i}, i ∈ H → i < k → π (ln A v i) ∈
      π '' ((S.erase (ln A v k) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := fun hi h =>
    Set.mem_image_of_mem _ (mem_coe.2 (mem_erase.2 ⟨inj h (hS.1 (hSH _ hi)) hkG, hSH _ hi⟩))
  have mr : ∀ {i}, i ∈ H → k < i → π (ln A v i) ∈
      π '' ((S.erase (ln A v k) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := fun hi h =>
    Set.mem_image_of_mem _ (mem_coe.2 (mem_erase.2 ⟨(inj h hkG (hS.1 (hSH _ hi))).symm, hSH _ hi⟩))
  have key : ∀ a ∈ H, ∀ b ∈ H, ∀ c' ∈ H, ∀ d ∈ H, a < k → k < b → c' < k → k < d →
      Above κ σ a k b → Below κ σ c' k d → False := by
    intro a ha b hb c' hc' d hd h1 h2 h3 h4 h5 h6
    have Ga := hS.1 (hSH a ha)
    have Gb := hS.1 (hSH b hb)
    have Gc := hS.1 (hSH c' hc')
    have Gd := hS.1 (hSH d hd)
    exact hS.2 _ hkG (mem_chords_cr (ml ha h1) (mr hb h2) (ml hc' h3) (mr hd h4) c
      (hc _ _ h1 Ga hkG) (hc _ _ h2 hkG Gb) (hc _ _ h3 Gc hkG) (hc _ _ h4 hkG Gd)
      (hR.above _ _ _ h1 h2 Ga Gb h5) (hR.below _ _ _ h3 h4 Gc Gd h6))
  exact ⟨fun h a ha b hb h3 h4 => (above_or_below κ σ h3 h4).resolve_right fun h5 =>
      key 0 h0 t h1 a ha b hb hk hk' h3 h4 h h5,
    fun h a ha b hb h3 h4 => (above_or_below κ σ h3 h4).resolve_left fun h5 =>
      key a ha b hb 0 h0 t h1 h3 h4 hk hk' h5 h⟩

end Lax219221Proofs
