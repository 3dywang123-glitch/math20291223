import Lax219221.Caps
import Lax219221.HoleNumbers
import Lax219221.LatticePolygons
import Lax219221.OneLineHoles
import Lax219221.OpenPairs
import Lax219221.PointSets
import Lax219221.Signatures
import Lax219221Proofs.Row

/-!
# Normal forms of the holes on one line and on two lines

`chs c` is the list of the possible sets of vertices on one of the two lines, up to a translation:
one point (`c = 0`), two neighbours (`c = 1`), and two or three points with the span `2^(c-1)`.
-/

namespace Lax219221Proofs

open Lax219221.Caps Lax219221.LatticePolygons Lax219221.OneLineHoles Lax219221.OpenPairs
  Lax219221.Signatures
open Lax219221.HoleNumbers (h)
open Lax219221.PointSets (Plane)
open Finset

/-- The span of a chain with the code `c`. -/
def sp : ℕ → ℤ
  | 0 => 0
  | c + 1 => 2 ^ c

/-- The chains with the code `c`. -/
def chs : ℕ → Finset (Finset ℤ)
  | 0 => {{0}}
  | 1 => {{0, 1}}
  | c + 2 => {{0, 2 ^ (c + 1)}, {0, 2 ^ c, 2 ^ (c + 1)}}

/-- The condition for a chain with the code `c`, for its first point. -/
def Cn (σ : Signature) (c : ℕ) : Prop := InK σ (c - 1) 0

theorem chs_mem {c : ℕ} {I : Finset ℤ} (h : I ∈ chs c) :
    0 ∈ I ∧ sp c ∈ I ∧ (∀ i ∈ I, 0 ≤ i ∧ i ≤ sp c) ∧ I.card ≤ 3 := by
  match c with
  | 0 => simp only [chs, mem_singleton] at h; subst h; simp [sp]
  | 1 =>
    simp only [chs, mem_singleton] at h; subst h
    refine ⟨by simp, by simp [sp], ?_, card_le_two.trans (by norm_num)⟩
    intro i hi; simp only [mem_insert, mem_singleton] at hi; simp only [sp, pow_zero]; omega
  | c + 2 =>
    have h2 : (0 : ℤ) < 2 ^ c := by positivity
    have h3 : (2 : ℤ) ^ (c + 1) = 2 * 2 ^ c := by ring
    simp only [chs, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · refine ⟨by simp, by simp [sp], ?_, card_le_two.trans (by norm_num)⟩
      intro i hi; simp only [mem_insert, mem_singleton] at hi; simp only [sp]; omega
    · refine ⟨by simp, by simp [sp], ?_, card_le_three⟩
      intro i hi; simp only [mem_insert, mem_singleton] at hi; simp only [sp]; omega

theorem exists_least {T : Finset ℤ} (h : T.Nonempty) : ∃ m ∈ T, ∀ x ∈ T.erase m, m < x :=
  ⟨T.min' h, min'_mem _ _, fun x hx => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hx
    exact lt_of_le_of_ne (min'_le _ _ h2) h1.symm⟩

theorem eq_insert_of_erase {T : Finset ℤ} {m : ℤ} (h : m ∈ T) {U : Finset ℤ} (hU : T.erase m = U) :
    T = insert m U := by rw [← hU, insert_erase h]

/-- Corollary 5 for finite sets. -/
theorem cap_class (κ : Kind) (σ : Signature) {I : Finset ℤ} (hI : IsCap κ σ (I : Set ℤ))
    (h0 : 0 ∈ I) (hpos : ∀ i ∈ I, 0 ≤ i) : ∃ c, I ∈ chs c ∧ Cn σ c := by
  have mono : ∀ {T : Set ℤ}, T ⊆ I → IsCap κ σ T := fun h i hi j hj => hI i (h hi) j (h hj)
  rcases (I.erase 0).eq_empty_or_nonempty with e0 | n0
  · refine ⟨0, ?_, inK_zero _ _⟩
    rw [eq_insert_of_erase h0 e0]; simp [chs]
  obtain ⟨a, ha, ha'⟩ := exists_least n0
  have a0 : 0 < a := by
    obtain ⟨h1, h2⟩ := mem_erase.1 ha
    have := hpos a h2; omega
  have aI := (mem_erase.1 ha).2
  rcases ((I.erase 0).erase a).eq_empty_or_nonempty with e1 | n1
  · have eI : I = {0, a} := by
      rw [eq_insert_of_erase h0 (eq_insert_of_erase ha e1)]; rfl
    obtain ⟨e, h1, h2⟩ := (cap_two κ σ a0).1 (mono (by
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact aI))
    rw [zero_add] at h1
    refine ⟨e + 1, ?_, by simpa [Cn] using h2⟩
    cases e with
    | zero => rw [eI, h1]; simp [chs]
    | succ e => rw [eI, h1]; simp [chs]
  obtain ⟨b, hb, hb'⟩ := exists_least n1
  have ab := ha' b hb
  have bI := (mem_erase.1 (mem_erase.1 hb).2).2
  rcases (((I.erase 0).erase a).erase b).eq_empty_or_nonempty with e2 | n2
  · have eI : I = {0, a, b} := by
      rw [eq_insert_of_erase h0 (eq_insert_of_erase ha (eq_insert_of_erase hb e2))]; rfl
    obtain ⟨e, h1, h1', h2⟩ := (cap_three κ σ a0 ab).1 (mono (by
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact h0
      · exact aI
      · exact bI))
    rw [zero_add] at h1 h1'
    exact ⟨e + 2, by rw [eI, h1, h1']; simp [chs], by simpa [Cn] using h2⟩
  · exfalso
    obtain ⟨c, hc⟩ := n2
    have bc := hb' c hc
    refine no_cap_four κ σ a0 ab bc (mono ?_)
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h0
    · exact aI
    · exact bI
    · exact (mem_erase.1 (mem_erase.1 (mem_erase.1 hc).2).2).2

theorem ln_add (A v : ℤ × ℤ) (i j : ℤ) : ln (ln A v i) v j = ln A v (i + j) := by
  apply Prod.ext <;> simp only [ln] <;> ring

theorem ln_injective {A v : ℤ × ℤ} (hv : v ≠ 0) : Function.Injective (ln A v) := by
  intro a b h
  simp only [ln, Prod.mk.injEq, add_right_inj] at h
  by_contra hab
  apply hv
  apply Prod.ext
  · exact (mul_right_injective₀ (sub_ne_zero.2 hab) (by simp only [Prod.fst_zero]; linarith [h.1]))
  · exact (mul_right_injective₀ (sub_ne_zero.2 hab) (by simp only [Prod.snd_zero]; linarith [h.2]))

/-- The first point can be taken as the base point. -/
theorem shift_line {A v : ℤ × ℤ} {T : Finset ℤ} (h : T.Nonempty) :
    ∃ i₀ ∈ T, ∃ T' : Finset ℤ, 0 ∈ T' ∧ (∀ i ∈ T', 0 ≤ i) ∧ T'.card = T.card ∧
      T.image (ln A v) = T'.image (ln (ln A v i₀) v) := by
  obtain ⟨m, hm, hm'⟩ := exists_least h
  refine ⟨m, hm, T.image fun i => i - m, mem_image.2 ⟨m, hm, by simp⟩, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    by_cases hjm : j = m
    · simp [hjm]
    · have := hm' j (mem_erase.2 ⟨hjm, hj⟩); omega
  · exact card_image_of_injective _ fun a b h => by simpa using h
  · rw [image_image]; congr 1; funext i; simp [ln_add]

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane} {S : Finset (ℤ × ℤ)}

/-- The lines may be directed to the right, or upwards if they are vertical. -/
theorem TwoLines.direct (h : TwoLines S) : ∃ A v w : ℤ × ℤ, det v w = 1 ∧ (0 < v.1 ∨ v = (0, 1)) ∧
    ∀ z ∈ S, ∃ i, z = ln A v i ∨ z = ln (A + w) v i := by
  obtain ⟨A, v, w, hd, hz⟩ := h
  have hz' : ∀ z ∈ S, ∃ i, z = ln A v i ∨ z = ln (A + w) v i := by
    intro z hzS
    obtain ⟨i, h, rfl | rfl, rfl⟩ := hz z hzS
    · exact ⟨i, Or.inl (co_ln A v w i)⟩
    · exact ⟨i, Or.inr (co_ln' A v w i)⟩
  by_cases hv : 0 < v.1 ∨ v = (0, 1)
  · exact ⟨A, v, w, hd, hv, hz'⟩
  refine ⟨A + w, (-v.1, -v.2), (-w.1, -w.2), by rw [← hd]; simp only [det]; ring, ?_, fun z hzS => ?_⟩
  · push Not at hv
    obtain ⟨h1, h2⟩ := hv
    rcases h1.lt_or_eq with h1 | h1
    · left; simpa using h1
    · right
      unfold det at hd
      rw [h1, zero_mul, zero_sub, ← neg_mul] at hd
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with h3 | h3
      · simp [h1, h3]
      · exact absurd (Prod.ext h1 (by simp; omega)) h2
  · obtain ⟨i, h | h⟩ := hz' z hzS
    · refine ⟨-i, Or.inr ?_⟩
      rw [h]; apply Prod.ext <;> simp only [ln, Prod.fst_add, Prod.snd_add] <;> ring
    · refine ⟨-i, Or.inl ?_⟩
      rw [h]; apply Prod.ext <;> simp only [ln, Prod.fst_add, Prod.snd_add] <;> ring

end Lax219221Proofs

namespace Lax219221.LatticePolygons.TwoLines
export Lax219221Proofs.TwoLines (direct)
end Lax219221.LatticePolygons.TwoLines

namespace Lax219221Proofs

open Lax219221.Caps Lax219221.LatticePolygons Lax219221.OneLineHoles Lax219221.OpenPairs
  Lax219221.Signatures
open Lax219221.HoleNumbers (h)
open Lax219221.PointSets (Plane)
open Finset

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane} {S : Finset (ℤ × ℤ)}

/-- `S` lies on one line with the direction `v`. -/
def OnLine (S : Finset (ℤ × ℤ)) (A v : ℤ × ℤ) (t : ℕ) (H : Finset ℤ) : Prop :=
  2 ≤ t ∧ 0 ∈ H ∧ (t : ℤ) ∈ H ∧ H ⊆ Icc 0 (t : ℤ) ∧ S = H.image (ln A v) ∧ H.card = S.card

/-- `S` consists of a chain `I` on one line and a chain `J` on the next line. -/
def OnLines (S : Finset (ℤ × ℤ)) (A v w : ℤ × ℤ) (I J : Finset ℤ) : Prop :=
  det v w = 1 ∧ S = I.image (ln A v) ∪ J.image (ln (A + w) v) ∧ I.card + J.card = S.card

theorem ne_zero_of_det {v w : ℤ × ℤ} (hd : det v w = 1) : v ≠ 0 := by
  rintro rfl; simp [det] at hd

theorem onLine_of_image {A v : ℤ × ℤ} (hv : v ≠ 0) {T : Finset ℤ} (h : S = T.image (ln A v))
    (h3 : 3 ≤ S.card) : ∃ A t H, OnLine S A v t H := by
  have hc : T.card = S.card := by rw [h, card_image_of_injective _ (ln_injective hv)]
  have hT : T.Nonempty := card_pos.1 (by omega)
  obtain ⟨i₀, -, T', h0, hpos, hc', e⟩ := shift_line (A := A) (v := v) hT
  have hT' : T'.Nonempty := ⟨0, h0⟩
  have hm : 0 ≤ T'.max' hT' := le_max' _ _ h0
  have hsub : T' ⊆ Icc 0 (T'.max' hT') := fun i hi => mem_Icc.2 ⟨hpos i hi, le_max' _ _ hi⟩
  have h4 := card_le_card hsub
  rw [Int.card_Icc] at h4
  refine ⟨ln A v i₀, (T'.max' hT').toNat, T', by omega, h0, ?_, ?_, by rw [h, e], by omega⟩
  · rw [Int.toNat_of_nonneg hm]; exact max'_mem _ _
  · rw [Int.toNat_of_nonneg hm]; exact hsub

/-- The normal forms for the lines with a given direction. -/
theorem split_lines {A v w : ℤ × ℤ} {κ : Kind} {σ : ℤ × ℤ → Signature} (hd : det v w = 1)
    (hz : ∀ z ∈ S, ∃ i, z = ln A v i ∨ z = ln (A + w) v i) (hR : ∀ A, Row K L π A v κ (σ A))
    (hp : Pert K L τ τ' π) (hS : Hl K L π S) (h3 : 3 ≤ S.card) :
    (∃ A t H, OnLine S A v t H) ∨
    ∃ A w c c' I J, OnLines S A v w I J ∧ I ∈ chs c ∧ J ∈ chs c' ∧ Cn (σ A).neg c ∧
      Cn (σ (A + w)) c' := by
  classical
  have hv := ne_zero_of_det hd
  let I := S.preimage (ln A v) (ln_injective hv).injOn
  let J := S.preimage (ln (A + w) v) (ln_injective hv).injOn
  have eS : S = I.image (ln A v) ∪ J.image (ln (A + w) v) := by
    ext z
    simp only [mem_union, mem_image, I, J, mem_preimage]
    constructor
    · intro hzS
      obtain ⟨i, h | h⟩ := hz z hzS
      · exact Or.inl ⟨i, h ▸ hzS, h.symm⟩
      · exact Or.inr ⟨i, h ▸ hzS, h.symm⟩
    · rintro (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩) <;> exact h
  rcases I.eq_empty_or_nonempty with hI | hI
  · left; rw [hI, image_empty, empty_union] at eS; exact onLine_of_image hv eS h3
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · left; rw [hJ, image_empty, union_empty] at eS; exact onLine_of_image hv eS h3
  right
  have dis : Disjoint (I.image (ln A v)) (J.image (ln (A + w) v)) := by
    rw [disjoint_left]
    intro z h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    obtain ⟨j, -, h⟩ := mem_image.1 h2
    simp only [ln, Prod.fst_add, Prod.snd_add, Prod.mk.injEq] at h
    unfold det at hd
    have h1 : w.1 = (i - j) * v.1 := by linarith [h.1]
    have h2 : w.2 = (i - j) * v.2 := by linarith [h.2]
    rw [h1, h2] at hd
    have : (0 : ℤ) = 1 := by rw [← hd]; ring
    omega
  have hcard : I.card + J.card = S.card := by
    conv_rhs => rw [eS]
    rw [card_union_of_disjoint dis, card_image_of_injective _ (ln_injective hv),
      card_image_of_injective _ (ln_injective hv)]
  obtain ⟨i₀, hi₀, I', I0, Ipos, Ic, Ie⟩ := shift_line (A := A) (v := v) hI
  obtain ⟨j₀, hj₀, J', J0, Jpos, Jc, Je⟩ := shift_line (A := A + w) (v := v) hJ
  let w' : ℤ × ℤ := (w.1 + (j₀ - i₀) * v.1, w.2 + (j₀ - i₀) * v.2)
  have eA : ln A v i₀ + w' = ln (A + w) v j₀ := by
    apply Prod.ext <;> simp only [ln, w', Prod.fst_add, Prod.snd_add] <;> ring
  have hd' : det v w' = 1 := by rw [← hd]; simp only [det, w']; ring
  rw [Ie, Je] at eS
  rw [← eA] at eS
  have mI : ∀ i ∈ I', ln (ln A v i₀) v i ∈ S := fun i hi => by
    rw [eS]; exact mem_union_left _ (mem_image_of_mem _ hi)
  have mJ : ∀ i ∈ J', ln (ln A v i₀ + w') v i ∈ S := fun i hi => by
    rw [eS]; exact mem_union_right _ (mem_image_of_mem _ hi)
  have cI : IsCap κ (σ (ln A v i₀)).neg (I' : Set ℤ) := by
    rw [isCap_neg]
    intro i hi j hj hij
    refine (hR _).up hp hS hij (mI i hi) (mI j hj) (mJ 0 J0) ?_
    have : v.1 * ((ln (ln A v i₀ + w') v 0).2 - (ln A v i₀).2) -
        v.2 * ((ln (ln A v i₀ + w') v 0).1 - (ln A v i₀).1) = det v w' := by
      simp only [ln, det, Prod.fst_add, Prod.snd_add]; ring
    rw [this, hd']; norm_num
  have cJ : IsCap κ (σ (ln A v i₀ + w')) (J' : Set ℤ) := by
    intro i hi j hj hij
    refine (hR _).down hp hS hij (mJ i hi) (mJ j hj) (mI 0 I0) ?_
    have : v.1 * ((ln (ln A v i₀) v 0).2 - (ln A v i₀ + w').2) -
        v.2 * ((ln (ln A v i₀) v 0).1 - (ln A v i₀ + w').1) = -det v w' := by
      simp only [ln, det, Prod.fst_add, Prod.snd_add]; ring
    rw [this, hd']; norm_num
  obtain ⟨c, hc, hc'⟩ := cap_class κ _ cI I0 Ipos
  obtain ⟨c', hc1, hc1'⟩ := cap_class κ _ cJ J0 Jpos
  exact ⟨ln A v i₀, w', c, c', I', J', ⟨hd', eS, by omega⟩, hc, hc1, hc', hc1'⟩

end Lax219221Proofs
