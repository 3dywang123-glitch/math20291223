import Lax219221.HoleNumbers
import Lax219221.LatticePolygons
import Lax219221.OneLineHoles
import Lax219221.OpenPairs
import Lax219221.PointSets
import Lax219221.Position
import Lax219221.PowersOfTwo
import Lax219221.Signatures
import Lax219221Proofs.Val

/-!
# The list of all holes of the perturbed grid

`cover` says that every hole with at least three vertices has one of seven forms.
-/

namespace Lax219221Proofs

open Lax219221.LatticePolygons Lax219221.OneLineHoles Lax219221.OpenPairs Lax219221.Position
  Lax219221.Signatures
open Lax219221.HoleNumbers (h)
open Lax219221.PointSets (Plane)
open Lax219221.PowersOfTwo (B)
open Finset

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane} {S : Finset (ℤ × ℤ)}

/-- The type of the function on a line with the direction `v`, `v.1 > 0`. -/
def lk (a : ℕ) : Kind := Kind.next^[vr a] .F

/-- The signature on a line through a point with the first coordinate `x`. -/
def ls (τ : Signature) (a : ℕ) (x : ℤ) : Signature := τ.restrict x (vr a) (vn a)

theorem Pert.row' (hp : Pert K L τ τ' π) (A : ℤ × ℤ) {v : ℤ × ℤ} (hv : 0 < v.1) :
    Row K L π A v (lk v.1.toNat) (ls τ v.1.toNat A.1) := hp.row A (by positivity) (v_spec' hv)

/-- The conditions for the first points of the two chains of a two-line hole. -/
def Q2 (τ : Signature) (c c' r : ℕ) (x x' : ℤ) : Prop :=
  (∀ l < c - 1, τ.s (r + l) x = 1) ∧ ∀ l < c' - 1, τ.s (r + l) x' = -1

theorem cn_restrict (τ : Signature) (x : ℤ) (r c : ℕ) (n : ℤ) :
    Cn (τ.restrict x r n) c ↔ ∀ l < c - 1, τ.s (r + l) x = -1 := by
  unfold Cn InK Signature.restrict
  simp

theorem cn_restrict_neg (τ : Signature) (x : ℤ) (r c : ℕ) (n : ℤ) :
    Cn (τ.restrict x r n).neg c ↔ ∀ l < c - 1, τ.s (r + l) x = 1 := by
  unfold Cn InK Signature.restrict
  simp [neg_eq_iff_eq_neg]

/-- The condition for a three-line hole; `x`, `a`, `a'` are the first coordinates of `A`, `v`, `w`. -/
def Q3 (τ : Signature) (x a a' : ℤ) : Prop :=
  (a < a' ∧ a % 2 = 1 ∧ a' % 2 = 0 ∧ τ.s 0 x = 1 ∧ τ.s (vr a'.toNat) x = -1) ∨
  (a' < a ∧ a' % 2 = 1 ∧ a % 2 = 0 ∧ τ.s 0 x = -1 ∧ τ.s (vr a.toNat) x = 1)

theorem above_012 (κ : Kind) (σ : Signature) : Above κ σ 0 1 2 ↔ σ.s 0 0 = -1 := by
  have h := above_mid κ σ 0 0 (inK_zero _ _)
  norm_num at h
  rw [h]
  have h1 : InK σ 1 1 ↔ σ.s 0 1 = -1 := by
    unfold InK
    constructor
    · exact fun h => h 0 (by norm_num)
    · intro h l hl; obtain rfl : l = 0 := by omega
      exact h
  have h2 : σ.s 0 1 = -σ.s 0 0 := σ.s0_neg (by norm_num)
  rw [h1, h2]
  rcases σ.sign 0 0 with h | h <;> simp [h]

theorem ls_zero (τ : Signature) (a : ℕ) (x : ℤ) : (ls τ a x).s 0 0 = τ.s (vr a) x := by
  simp [ls, Signature.restrict]

/-- The midpoint of a side, if the third point lies to the left. -/
theorem mid_up (hp : Pert K L τ τ' π) (hS : Hl K L π S) {B u C : ℤ × ℤ} (hu : 0 < u.1)
    (h0 : ln B u 0 ∈ S) (h2 : ln B u 2 ∈ S) (hC : C ∈ S)
    (h : 0 < u.1 * (C.2 - B.2) - u.2 * (C.1 - B.1)) : τ.s (vr u.1.toNat) B.1 = 1 := by
  have h1 := (hp.row' B hu).up hp hS (by norm_num) h0 h2 hC h 1 (by norm_num) (by norm_num)
  rw [← not_above _ _ (by norm_num) (by norm_num), above_012, ls_zero] at h1
  exact (τ.sign _ _).resolve_right h1

/-- The midpoint of a side, if the third point lies to the right. -/
theorem mid_down (hp : Pert K L τ τ' π) (hS : Hl K L π S) {B u C : ℤ × ℤ} (hu : 0 < u.1)
    (h0 : ln B u 0 ∈ S) (h2 : ln B u 2 ∈ S) (hC : C ∈ S)
    (h : u.1 * (C.2 - B.2) - u.2 * (C.1 - B.1) < 0) : τ.s (vr u.1.toNat) B.1 = -1 := by
  have h1 := (hp.row' B hu).down hp hS (by norm_num) h0 h2 hC h 1 (by norm_num) (by norm_num)
  rwa [above_012, ls_zero] at h1

theorem three_cond (hp : Pert K L τ τ' π) (hS : Hl K L π S) {A v w : ℤ × ℤ} (hd : det v w = 1)
    (h0 : co A v w 0 0 ∈ S) (h1 : co A v w 2 0 ∈ S) (h2 : co A v w 0 2 ∈ S) (hv : 0 < v.1)
    (hw : 0 < w.1) : Q3 τ A.1 v.1 w.1 := by
  have e1 : ln A v 0 = co A v w 0 0 := by apply Prod.ext <;> simp only [ln, co] <;> ring
  have e2 : ln A v 2 = co A v w 2 0 := by apply Prod.ext <;> simp only [ln, co] <;> ring
  have e3 : ln A w 0 = co A v w 0 0 := by apply Prod.ext <;> simp only [ln, co] <;> ring
  have e4 : ln A w 2 = co A v w 0 2 := by apply Prod.ext <;> simp only [ln, co] <;> ring
  have s1 := mid_up hp hS (B := A) hv (e1 ▸ h0) (e2 ▸ h1) h2 (by
    have : v.1 * ((co A v w 0 2).2 - A.2) - v.2 * ((co A v w 0 2).1 - A.1) = 2 * det v w := by
      simp only [co, det]; ring
    rw [this, hd]; norm_num)
  have s2 := mid_down hp hS (B := A) hw (e3 ▸ h0) (e4 ▸ h2) h1 (by
    have : w.1 * ((co A v w 2 0).2 - A.2) - w.2 * ((co A v w 2 0).1 - A.1) = -(2 * det v w) := by
      simp only [co, det]; ring
    rw [this, hd]; norm_num)
  have odd0 : ∀ {z : ℤ}, 0 < z → z % 2 = 1 → vr z.toNat = 0 := fun h1 h2 => vr_odd (by omega)
  have par : ¬(v.1 % 2 = 0 ∧ w.1 % 2 = 0) := by
    rintro ⟨p, q⟩
    obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero p
    obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero q
    have : 2 * (a * w.2 - v.2 * b) = 1 := by rw [← hd]; simp only [det, ha, hb]; ring
    omega
  rcases Int.emod_two_eq_zero_or_one v.1 with p | p <;> rcases Int.emod_two_eq_zero_or_one w.1 with q | q
  · exact absurd ⟨p, q⟩ par
  · right
    rw [odd0 hw q] at s2
    refine ⟨?_, q, p, s2, s1⟩
    by_contra hlt
    -- the side from `A + 2 v` to `A + 2 w`
    let B : ℤ × ℤ := co A v w 2 0
    let u : ℤ × ℤ := (w.1 - v.1, w.2 - v.2)
    have hu : 0 < u.1 := by simp only [u]; omega
    have e5 : ln B u 0 = co A v w 2 0 := by apply Prod.ext <;> simp only [ln, co, B, u] <;> ring
    have e6 : ln B u 2 = co A v w 0 2 := by apply Prod.ext <;> simp only [ln, co, B, u] <;> ring
    have s3 := mid_up hp hS (B := B) (u := u) hu (e5 ▸ h1) (e6 ▸ h2) h0 (by
      have : u.1 * ((co A v w 0 0).2 - B.2) - u.2 * ((co A v w 0 0).1 - B.1) = 2 * det v w := by
        simp only [co, det, B, u]; ring
      rw [this, hd]; norm_num)
    rw [odd0 hu (by simp only [u]; omega)] at s3
    have : τ.s 0 B.1 = τ.s 0 A.1 := τ.s0_eq (by simp only [B, co]; omega)
    rw [this, s2] at s3; norm_num at s3
  · left
    rw [odd0 hv p] at s1
    refine ⟨?_, p, q, s1, s2⟩
    by_contra hlt
    -- the side from `A + 2 w` to `A + 2 v`
    let B : ℤ × ℤ := co A v w 0 2
    let u : ℤ × ℤ := (v.1 - w.1, v.2 - w.2)
    have hu : 0 < u.1 := by simp only [u]; omega
    have e5 : ln B u 0 = co A v w 0 2 := by apply Prod.ext <;> simp only [ln, co, B, u] <;> ring
    have e6 : ln B u 2 = co A v w 2 0 := by apply Prod.ext <;> simp only [ln, co, B, u] <;> ring
    have s3 := mid_down hp hS (B := B) (u := u) hu (e5 ▸ h2) (e6 ▸ h1) h0 (by
      have : u.1 * ((co A v w 0 0).2 - B.2) - u.2 * ((co A v w 0 0).1 - B.1) = -(2 * det v w) := by
        simp only [co, det, B, u]; ring
      rw [this, hd]; norm_num)
    rw [odd0 hu (by simp only [u]; omega)] at s3
    have : τ.s 0 B.1 = τ.s 0 A.1 := τ.s0_eq (by simp only [B, co]; omega)
    rw [this, s1] at s3; norm_num at s3
  · rw [odd0 hv p] at s1; rw [odd0 hw q, s1] at s2; norm_num at s2

/-! ### Triangles and parallelograms -/

/-- The set of the points `A + i v + j w` with `(i, j)` in the pattern `P`. -/
def tp (P : Finset (ℤ × ℤ)) (A v w : ℤ × ℤ) : Finset (ℤ × ℤ) := P.image fun p => co A v w p.1 p.2

/-- An empty lattice triangle. -/
def triP : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}

/-- An empty lattice parallelogram. -/
def parP : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1)}

/-- The vertices of a triangle of area `2`. -/
def verP : Finset (ℤ × ℤ) := {(0, 0), (2, 0), (0, 2)}

/-- The midpoints of its sides. -/
def midP : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (1, 1)}

theorem co_injective {A v w : ℤ × ℤ} (hd : det v w = 1) :
    Function.Injective fun p : ℤ × ℤ => co A v w p.1 p.2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [co, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  unfold det at hd
  have e1 : (a - c) * v.1 + (b - d) * w.1 = 0 := by linarith
  have e2 : (a - c) * v.2 + (b - d) * w.2 = 0 := by linarith
  have f1 : a - c = 0 := by linear_combination w.2 * e1 - w.1 * e2 - (a - c) * hd
  have f2 : b - d = 0 := by linear_combination v.1 * e2 - v.2 * e1 - (b - d) * hd
  exact Prod.ext (by simpa using sub_eq_zero.1 f1) (by simpa using sub_eq_zero.1 f2)

theorem card_tp {A v w : ℤ × ℤ} (hd : det v w = 1) (P : Finset (ℤ × ℤ)) :
    (tp P A v w).card = P.card := card_image_of_injective _ (co_injective hd)

theorem tp_congr {A v w A' v' w' : ℤ × ℤ} {P P' : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℤ × ℤ)
    (h : ∀ p : ℤ × ℤ, co A' v' w' p.1 p.2 = co A v w (f p).1 (f p).2) (hP : P'.image f = P) :
    tp P A v w = tp P' A' v' w' := by
  rw [← hP, tp, tp, image_image]
  exact image_congr fun p _ => (h p).symm

theorem tri_rot (A v w : ℤ × ℤ) :
    tp triP A v w = tp triP (co A v w 1 0) (w.1 - v.1, w.2 - v.2) (-v.1, -v.2) := by
  refine tp_congr (fun p => (1 - p.1 - p.2, p.1)) (fun p => ?_) (by decide)
  apply Prod.ext <;> simp only [co] <;> ring

theorem par_rot (A v w : ℤ × ℤ) :
    tp parP A v w = tp parP (co A v w 1 0) w (-v.1, -v.2) := by
  refine tp_congr (fun p => (1 - p.2, p.1)) (fun p => ?_) (by decide)
  apply Prod.ext <;> simp only [co] <;> ring

theorem ver_rot (A v w : ℤ × ℤ) {T : Finset (ℤ × ℤ)} (hT : T ⊆ midP) : ∃ T' ⊆ midP,
    tp (verP ∪ T) A v w =
      tp (verP ∪ T') (co A v w 2 0) (w.1 - v.1, w.2 - v.2) (-v.1, -v.2) := by
  refine ⟨T.image fun p => (p.2, 2 - p.1 - p.2), ?_, ?_⟩
  · exact (image_subset_image hT).trans (by decide)
  · refine tp_congr (fun p => (2 - p.1 - p.2, p.1)) (fun p => ?_) ?_
    · apply Prod.ext <;> simp only [co] <;> ring
    · rw [image_union, image_image]
      have e : ((fun p : ℤ × ℤ => (2 - p.1 - p.2, p.1)) ∘ fun p : ℤ × ℤ => (p.2, 2 - p.1 - p.2)) = id := by
        funext p; apply Prod.ext <;> simp
      have e' : verP.image (fun p : ℤ × ℤ => (2 - p.1 - p.2, p.1)) = verP := by decide
      rw [e, image_id, e']

theorem det_rot {v w : ℤ × ℤ} (h : det v w = 1) : det (w.1 - v.1, w.2 - v.2) (-v.1, -v.2) = 1 := by
  rw [← h]; simp only [det]; ring

theorem det_rot' {v w : ℤ × ℤ} (h : det v w = 1) : det w (-v.1, -v.2) = 1 := by
  rw [← h]; simp only [det]; ring

/-- We may start with the leftmost vertex. -/
theorem tri_left {A v w : ℤ × ℤ} (hd : det v w = 1) (hS : S = tp triP A v w) :
    ∃ A v w, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp triP A v w := by
  rcases (by omega : (0 ≤ v.1 ∧ 0 ≤ w.1) ∨ (0 ≤ w.1 - v.1 ∧ 0 ≤ -v.1) ∨
    (0 ≤ -v.1 - (w.1 - v.1) ∧ 0 ≤ -(w.1 - v.1))) with h | h | h
  · exact ⟨A, v, w, hd, h.1, h.2, hS⟩
  · exact ⟨_, _, _, det_rot hd, h.1, h.2, hS.trans (tri_rot A v w)⟩
  · exact ⟨_, _, _, det_rot (det_rot hd), h.1, h.2, (hS.trans (tri_rot A v w)).trans (tri_rot _ _ _)⟩

theorem par_left {A v w : ℤ × ℤ} (hd : det v w = 1) (hS : S = tp parP A v w) :
    ∃ A v w, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp parP A v w := by
  rcases (by omega : (0 ≤ v.1 ∧ 0 ≤ w.1) ∨ (0 ≤ w.1 ∧ 0 ≤ -v.1) ∨ (0 ≤ -v.1 ∧ 0 ≤ -w.1) ∨
    (0 ≤ -w.1 ∧ 0 ≤ - -v.1)) with h | h | h | h
  · exact ⟨A, v, w, hd, h.1, h.2, hS⟩
  · exact ⟨_, _, _, det_rot' hd, h.1, h.2, hS.trans (par_rot A v w)⟩
  · exact ⟨_, _, _, det_rot' (det_rot' hd), h.1, h.2,
      (hS.trans (par_rot A v w)).trans (par_rot _ _ _)⟩
  · exact ⟨_, _, _, det_rot' (det_rot' (det_rot' hd)), h.1, h.2,
      ((hS.trans (par_rot A v w)).trans (par_rot _ _ _)).trans (par_rot _ _ _)⟩

theorem ver_left {A v w : ℤ × ℤ} {T : Finset (ℤ × ℤ)} (hT : T ⊆ midP) (hd : det v w = 1)
    (hS : S = tp (verP ∪ T) A v w) :
    ∃ A v w, ∃ T ⊆ midP, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp (verP ∪ T) A v w := by
  rcases (by omega : (0 ≤ v.1 ∧ 0 ≤ w.1) ∨ (0 ≤ w.1 - v.1 ∧ 0 ≤ -v.1) ∨
    (0 ≤ -v.1 - (w.1 - v.1) ∧ 0 ≤ -(w.1 - v.1))) with h | h | h
  · exact ⟨A, v, w, T, hT, hd, h.1, h.2, hS⟩
  · obtain ⟨T', hT', e⟩ := ver_rot A v w hT
    exact ⟨_, _, _, T', hT', det_rot hd, h.1, h.2, hS.trans e⟩
  · obtain ⟨T', hT', e⟩ := ver_rot A v w hT
    obtain ⟨T'', hT'', e'⟩ := ver_rot (co A v w 2 0) (w.1 - v.1, w.2 - v.2) (-v.1, -v.2) hT'
    exact ⟨_, _, _, T'', hT'', det_rot (det_rot hd), h.1, h.2, (hS.trans e).trans e'⟩

theorem ThreeLines.form (h : ThreeLines S) : ∃ A v w, ∃ T ⊆ midP, det v w = 1 ∧
    S = tp (verP ∪ T) A v w := by
  classical
  obtain ⟨A, v, w, hd, h0, h1, h2, h3⟩ := h
  refine ⟨A, v, w, midP.filter fun p => co A v w p.1 p.2 ∈ S, filter_subset _ _, hd, ?_⟩
  ext z
  simp only [tp, mem_image, mem_union, mem_filter]
  constructor
  · intro hz
    obtain ⟨i, j, hi, hj, hij, rfl⟩ := h3 z hz
    refine ⟨(i, j), ?_, rfl⟩
    have hi' : i ≤ 2 := by omega
    have hj' : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> first | omega | simp [verP, midP, hz]
  · rintro ⟨p, hp | ⟨-, hp⟩, rfl⟩
    · simp only [verP, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    · exact hp

end Lax219221Proofs

namespace Lax219221.LatticePolygons.ThreeLines
export Lax219221Proofs.ThreeLines (form)
end Lax219221.LatticePolygons.ThreeLines

namespace Lax219221Proofs

open Lax219221.LatticePolygons Lax219221.OneLineHoles Lax219221.OpenPairs Lax219221.Position
  Lax219221.Signatures
open Lax219221.HoleNumbers (h)
open Lax219221.PointSets (Plane)
open Lax219221.PowersOfTwo (B)
open Finset

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane} {S : Finset (ℤ × ℤ)}

/-- The list of all holes. -/
theorem cover (hp : Pert K L τ τ' π) (hS : Hl K L π S) (h3 : 3 ≤ S.card) :
    -- one line
    (∃ A v t H, 0 < v.1 ∧ Int.gcd v.1 v.2 = 1 ∧ OnLine S A v t H) ∨
    (∃ A t H, OnLine S A (0, 1) t H) ∨
    -- two lines
    (∃ A v w c c' I J, 0 < v.1 ∧ OnLines S A v w I J ∧ I ∈ chs c ∧ J ∈ chs c' ∧
      Q2 τ c c' (vr v.1.toNat) A.1 (A.1 + w.1) ∧ ¬(c ≤ 1 ∧ c' ≤ 1)) ∨
    (∃ A w c c' I J, OnLines S A (0, 1) w I J ∧ I ∈ chs c ∧ J ∈ chs c' ∧
      Q2 τ' c c' 0 A.2 (A.2 + w.2)) ∨
    -- triangles and parallelograms without further lattice points
    (∃ A v w, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp triP A v w) ∨
    (∃ A v w, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp parP A v w) ∨
    -- three lines
    (∃ A v w, ∃ T ⊆ midP, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp (verP ∪ T) A v w ∧
      (0 < v.1 → 0 < w.1 → Q3 τ A.1 v.1 w.1)) := by
  have small : ∀ {A v w : ℤ × ℤ} {c c' : ℕ} {I J : Finset ℤ}, OnLines S A v w I J → I ∈ chs c →
      J ∈ chs c' → c ≤ 1 → c' ≤ 1 → (∃ A v w, det v w = 1 ∧ S = tp triP A v w) ∨
        ∃ A v w, det v w = 1 ∧ S = tp parP A v w := by
    rintro A v w c c' I J ⟨hd, eS, hc⟩ hI hJ h1 h2
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    rcases (by omega : c' = 0 ∨ c' = 1) with rfl | rfl <;>
    simp only [chs, mem_singleton] at hI hJ <;> subst hI <;> subst hJ
    · simp at hc; omega
    · refine Or.inl ⟨A, (v.1 + w.1, v.2 + w.2), w, by rw [← hd]; simp only [det]; ring, ?_⟩
      rw [eS]
      ext z
      simp only [tp, triP, mem_union, mem_image, mem_insert, mem_singleton, ln, co, Prod.fst_add,
        Prod.snd_add, exists_eq_or_imp, exists_eq_left, eq_comm (b := z)]
      have e1 : ((A.1 + 0 * v.1, A.2 + 0 * v.2) : ℤ × ℤ) =
        (A.1 + 0 * (v.1 + w.1) + 0 * w.1, A.2 + 0 * (v.2 + w.2) + 0 * w.2) := by ext <;> simp
      have e2 : ((A.1 + w.1 + 0 * v.1, A.2 + w.2 + 0 * v.2) : ℤ × ℤ) =
        (A.1 + 0 * (v.1 + w.1) + 1 * w.1, A.2 + 0 * (v.2 + w.2) + 1 * w.2) := by ext <;> simp
      have e3 : ((A.1 + w.1 + 1 * v.1, A.2 + w.2 + 1 * v.2) : ℤ × ℤ) =
        (A.1 + 1 * (v.1 + w.1) + 0 * w.1, A.2 + 1 * (v.2 + w.2) + 0 * w.2) := by ext <;> simp <;> ring
      rw [e1, e2, e3]; tauto
    · refine Or.inl ⟨A, v, w, hd, ?_⟩
      rw [eS]
      ext z
      simp only [tp, triP, mem_union, mem_image, mem_insert, mem_singleton, ln, co, Prod.fst_add,
        Prod.snd_add, exists_eq_or_imp, exists_eq_left, eq_comm (b := z)]
      simp only [zero_mul, one_mul, add_zero]; tauto
    · refine Or.inr ⟨A, v, w, hd, ?_⟩
      rw [eS]
      ext z
      simp only [tp, parP, mem_union, mem_image, mem_insert, mem_singleton, ln, co, Prod.fst_add,
        Prod.snd_add, exists_eq_or_imp, exists_eq_left, eq_comm (b := z)]
      have e3 : ((A.1 + w.1 + 1 * v.1, A.2 + w.2 + 1 * v.2) : ℤ × ℤ) =
        (A.1 + 1 * v.1 + 1 * w.1, A.2 + 1 * v.2 + 1 * w.2) := by ext <;> simp <;> ring
      rw [e3]; simp only [zero_mul, one_mul, add_zero]; tauto
  rcases classify (hS.thin hp) (by omega) with h | h
  · obtain ⟨A, v, w, hd, hv | rfl, hz⟩ := h.direct
    · rcases split_lines (κ := lk v.1.toNat) (σ := fun A => ls τ v.1.toNat A.1) hd hz
        (fun A => hp.row' A hv) hp hS h3 with ⟨B, t, H, h1⟩ | ⟨B, w', c, c', I, J, h1, h2, h2', h4, h5⟩
      · refine Or.inl ⟨B, v, t, H, hv, ?_, h1⟩
        rw [← Int.isCoprime_iff_gcd_eq_one]
        exact ⟨w.2, -w.1, by rw [← hd]; simp only [det]; ring⟩
      · by_cases hc : c ≤ 1 ∧ c' ≤ 1
        · rcases small h1 h2 h2' hc.1 hc.2 with ⟨A, v, w, a, b⟩ | ⟨A, v, w, a, b⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tri_left a b)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (par_left a b))))))
        · refine Or.inr (Or.inr (Or.inl ⟨B, v, w', c, c', I, J, hv, h1, h2, h2', ⟨?_, ?_⟩, hc⟩))
          · exact (cn_restrict_neg _ _ _ _ _).1 h4
          · exact (cn_restrict _ _ _ _ _).1 h5
    · rcases split_lines (κ := .F) (σ := fun A => τ'.restrict A.2 0 0) hd hz
        (fun A => hp.col A) hp hS h3 with ⟨B, t, H, h1⟩ | ⟨B, w', c, c', I, J, h1, h2, h2', h4, h5⟩
      · exact Or.inr (Or.inl ⟨B, t, H, h1⟩)
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨B, w', c, c', I, J, h1, h2, h2', ?_, ?_⟩)))
        · exact (cn_restrict_neg _ _ _ _ _).1 h4
        · exact (cn_restrict _ _ _ _ _).1 h5
  · obtain ⟨A, v, w, T, hT, hd, e⟩ := h.form
    obtain ⟨A, v, w, T, hT, hd, h1, h2, e⟩ := ver_left hT hd e
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, v, w, T, hT, hd, h1, h2, e, fun p q => ?_⟩)))))
    have m : ∀ p ∈ verP, co A v w p.1 p.2 ∈ S := fun p hp => by
      rw [e]; exact mem_image_of_mem (fun p : ℤ × ℤ => co A v w p.1 p.2) (mem_union_left _ hp)
    exact three_cond hp hS hd (m (0, 0) (by decide)) (m (2, 0) (by decide)) (m (0, 2) (by decide)) p q

end Lax219221Proofs
