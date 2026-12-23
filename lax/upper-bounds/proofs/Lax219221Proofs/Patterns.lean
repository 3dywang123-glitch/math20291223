import Lax219221.HoleNumbers
import Lax219221.LatticePolygons
import Lax219221.OneLineHoles
import Lax219221.PerturbedGrid
import Lax219221.PointSets
import Lax219221.Position
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.Classes

/-!
# Triangles, parallelograms and three-line holes
-/

namespace Lax219221Proofs

open Lax219221.LatticePolygons Lax219221.OneLineHoles Lax219221.Position Lax219221.Signatures
  Lax219221.TwoLineSums
open Lax219221.HoleNumbers (h)
open Lax219221.PerturbedGrid (grid)
open Lax219221.PointSets (Plane)
open Finset

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane} {k : ℕ} {F : Finset (Finset (ℤ × ℤ))}
  {S : Finset (ℤ × ℤ)}

/-- The pairs of first coordinates of `v` and `w`. -/
noncomputable def Cop (K : ℕ) : Finset (ℕ × ℕ) := (range K ×ˢ range K).filter fun q => q.1.Coprime q.2

/-- The coordinates of a pattern. -/
theorem tp_data {P : Finset (ℤ × ℤ)} {A v w : ℤ × ℤ} (hl : Hl K L π S) (hd : det v w = 1)
    (hv : 0 ≤ v.1) (hw : 0 ≤ w.1) (hS : S = tp P A v w) (h0 : (0, 0) ∈ P) :
    ∃ (a a' x : ℕ) (y b b' : ℤ), A = ((x : ℤ), y) ∧ v = ((a : ℤ), b) ∧ w = ((a' : ℤ), b') ∧
      (a : ℤ) * b' - b * a' = 1 ∧ a.Coprime a' ∧ ∀ q ∈ P,
        (0 ≤ (x : ℤ) + q.1 * a + q.2 * a' ∧ (x : ℤ) + q.1 * a + q.2 * a' < K) ∧
        (0 ≤ y + q.1 * b + q.2 * b' ∧ y + q.1 * b + q.2 * b' < L) := by
  obtain ⟨x, y⟩ := A
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := w
  have g : ∀ q ∈ P, co (x, y) (a, b) (a', b') q.1 q.2 ∈ grid K L := fun q hq =>
    hl.1 (hS ▸ mem_image_of_mem _ hq)
  have g0 := mem_grid.1 (g _ h0)
  simp only [co, zero_mul, add_zero] at g0
  simp only at hv hw
  lift x to ℕ using g0.1.1
  lift a to ℕ using hv
  lift a' to ℕ using hw
  simp only [det] at hd
  refine ⟨a, a', x, y, b, b', rfl, rfl, rfl, hd, ?_, fun q hq => ?_⟩
  · exact Nat.isCoprime_iff_coprime.1 ⟨b', -b, by linear_combination hd⟩
  · have := mem_grid.1 (g q hq)
    simpa only [co] using this

/-- `ρ` gives the vertex on the right. -/
theorem pat_bound (Ps : Finset (Finset (ℤ × ℤ))) (ρ : ℕ × ℕ → ℕ × ℕ) (X : ℕ × ℕ → Finset ℕ)
    (D : ℕ × ℕ → ℕ) (hD : ∀ q ∈ Cop K, 0 < D q ∧ D q = (ρ q).1 * q.1 + (ρ q).2 * q.2)
    (h : ∀ S ∈ F, ∃ P ∈ Ps, ∃ (a a' x : ℕ) (y b b' : ℤ), S = tp P (x, y) (a, b) (a', b') ∧
      (a : ℤ) * b' - b * a' = 1 ∧ (a, a') ∈ Cop K ∧ x ∈ X (a, a') ∧ (0 ≤ y ∧ y < L) ∧
      (0 ≤ y + (ρ (a, a')).1 * b + (ρ (a, a')).2 * b' ∧
        y + (ρ (a, a')).1 * b + (ρ (a, a')).2 * b' < L)) :
    (F.card : ℝ) ≤ Ps.card * ∑ q ∈ Cop K, ((X q).card : ℝ) * (L * (L / D q + 1)) := by
  classical
  have key := card_param F ((Cop K).sigma fun q => (X q).sigma fun _ => Ps)
    (fun i (t : ℤ × ℤ × ℤ) S => S = tp i.2.2 (i.2.1, t.1) (i.1.1, t.2.1) (i.1.2, t.2.2) ∧
      (i.1.1 : ℤ) * t.2.2 - t.2.1 * i.1.2 = 1 ∧ (0 ≤ t.1 ∧ t.1 < L) ∧
      (0 ≤ t.1 + (ρ i.1).1 * t.2.1 + (ρ i.1).2 * t.2.2 ∧
        t.1 + (ρ i.1).1 * t.2.1 + (ρ i.1).2 * t.2.2 < L))
    (fun i => L * (L / D i.1 + 1)) ?_ ?_ ?_
  · refine key.trans (le_of_eq ?_)
    simp only [sum_sigma, sum_const, nsmul_eq_mul, card_sigma, smul_eq_mul, Nat.cast_mul]
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    ring
  · intro S hS
    obtain ⟨P, hP, a, a', x, y, b, b', h1, h2, h3, h4, h5, h6⟩ := h S hS
    exact ⟨⟨(a, a'), x, P⟩, mem_sigma.2 ⟨h3, mem_sigma.2 ⟨h4, hP⟩⟩, (y, b, b'), h1, h2, h5, h6⟩
  · rintro i t S S' ⟨h1, -⟩ ⟨h2, -⟩
    rw [h1, h2]
  · rintro ⟨q, x, P⟩ hi T hT
    obtain ⟨d0, d1⟩ := hD q (mem_sigma.1 hi).1
    have hT' := fun t ht => (hT t ht).choose_spec.2
    simp only at hT' ⊢
    refine y_count (a := q.1) (a' := q.2) (α := (ρ q).1) (β := (ρ q).2) (γ := 0) (δ := 0)
      (by rw [d1]; push_cast; ring) d0 (fun t ht => (hT' t ht).1) (fun t ht => ?_) fun t ht => ?_
    · have := (hT' t ht).2.1; constructor <;> linarith
    · have := (hT' t ht).2.2; constructor <;> linarith

theorem max_pos {q : ℕ × ℕ} (h : q ∈ Cop K) : 0 < max q.1 q.2 := by
  have h2 := (mem_filter.1 h).2
  by_contra h0
  have a : q.1 = 0 := by omega
  have b : q.2 = 0 := by omega
  rw [a, b] at h2
  simp at h2

/-- Empty lattice triangles. -/
theorem tri_bound (h : ∀ S ∈ F, Hl K L π S ∧
      ∃ A v w, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp triP A v w) :
    (F.card : ℝ) ≤ ∑ q ∈ Cop K, ((K - max q.1 q.2 : ℕ) : ℝ) *
      (L * (L / (max q.1 q.2 : ℕ) + 1)) := by
  have key := pat_bound (K := K) (L := L) (F := F) {triP} (fun q => if q.2 ≤ q.1 then (1, 0) else (0, 1))
    (fun q => range (K - max q.1 q.2)) (fun q => max q.1 q.2) (fun q hq => ⟨max_pos hq, ?_⟩) ?_
  · simpa only [card_singleton, Nat.cast_one, one_mul, card_range] using key
  · split_ifs with h' <;> simp only <;> omega
  · intro S hS
    obtain ⟨hl, A, v, w, hd, hv, hw, h1⟩ := h S hS
    obtain ⟨a, a', x, y, b, b', rfl, rfl, rfl, e1, e2, e3⟩ := tp_data hl hd hv hw h1 (by simp [triP])
    have q0 := e3 (0, 0) (by simp [triP])
    have q1 := e3 (1, 0) (by simp [triP])
    have q2 := e3 (0, 1) (by simp [triP])
    simp only [zero_mul, one_mul, add_zero] at q0 q1 q2
    refine ⟨triP, mem_singleton_self _, a, a', x, y, b, b', h1, e1, mem_filter.2 ⟨mem_product.2
      ⟨mem_range.2 (by simp only; omega), mem_range.2 (by simp only; omega)⟩, e2⟩,
      mem_range.2 (by simp only; omega), q0.2, ?_⟩
    split_ifs with h'
    · simpa using q1.2
    · simpa using q2.2

/-- Empty lattice parallelograms. -/
theorem par_bound (h : ∀ S ∈ F, Hl K L π S ∧
      ∃ A v w, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp parP A v w) :
    (F.card : ℝ) ≤ ∑ q ∈ Cop K, ((K - (q.1 + q.2) : ℕ) : ℝ) *
      (L * (L / (q.1 + q.2 : ℕ) + 1)) := by
  have key := pat_bound (K := K) (L := L) (F := F) {parP} (fun q => (1, 1))
    (fun q => range (K - (q.1 + q.2))) (fun q => q.1 + q.2) (fun q hq => ⟨?_, ?_⟩) ?_
  · simpa only [card_singleton, Nat.cast_one, one_mul, card_range] using key
  · have := max_pos hq; omega
  · simp only; omega
  · intro S hS
    obtain ⟨hl, A, v, w, hd, hv, hw, h1⟩ := h S hS
    obtain ⟨a, a', x, y, b, b', rfl, rfl, rfl, e1, e2, e3⟩ := tp_data hl hd hv hw h1 (by simp [parP])
    have q0 := e3 (0, 0) (by simp [parP])
    have q1 := e3 (1, 1) (by simp [parP])
    have q2 := e3 (1, 0) (by simp [parP])
    have q3 := e3 (0, 1) (by simp [parP])
    simp only [zero_mul, one_mul, add_zero] at q0 q1 q2 q3
    refine ⟨parP, mem_singleton_self _, a, a', x, y, b, b', h1, e1, mem_filter.2 ⟨mem_product.2
      ⟨mem_range.2 (by simp only; omega), mem_range.2 (by simp only; omega)⟩, e2⟩,
      mem_range.2 (by simp only; omega), q0.2, ?_⟩
    simpa using q1.2

open Classical in
/-- The positions of the three-line holes. -/
noncomputable def X3 (K : ℕ) (τ : Signature) (q : ℕ × ℕ) : Finset ℕ :=
  (range (K - 2 * max q.1 q.2)).filter fun x => 0 < q.1 → 0 < q.2 → Q3 τ x q.1 q.2

/-- Three-line holes. -/
theorem three_bound (h3 : 3 ≤ k) (h : ∀ S ∈ F, S.card = k ∧ Hl K L π S ∧
      ∃ A v w, ∃ T ⊆ midP, det v w = 1 ∧ 0 ≤ v.1 ∧ 0 ≤ w.1 ∧ S = tp (verP ∪ T) A v w ∧
        (0 < v.1 → 0 < w.1 → Q3 τ A.1 v.1 w.1)) :
    (F.card : ℝ) ≤ (Nat.choose 3 (k - 3) : ℝ) * ∑ q ∈ Cop K, ((X3 K τ q).card : ℝ) *
      (L * (L / (2 * max q.1 q.2 : ℕ) + 1)) := by
  classical
  have hc : ((midP.powersetCard (k - 3)).image fun T => verP ∪ T).card ≤ Nat.choose 3 (k - 3) := by
    refine card_image_le.trans (le_of_eq ?_)
    rw [card_powersetCard]; rfl
  have key := pat_bound (K := K) (L := L) (F := F) ((midP.powersetCard (k - 3)).image fun T => verP ∪ T)
    (fun q => if q.2 ≤ q.1 then (2, 0) else (0, 2))
    (X3 K τ) (fun q => 2 * max q.1 q.2) (fun q hq => ⟨?_, ?_⟩) ?_
  · exact key.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (sum_nonneg fun _ _ => by positivity))
  · have := max_pos hq; omega
  · split_ifs with h' <;> simp only <;> omega
  · intro S hS
    obtain ⟨hk, hl, A, v, w, T, hT, hd, hv, hw, h1, hQ⟩ := h S hS
    have m : ∀ q ∈ verP, q ∈ verP ∪ T := fun q hq => mem_union_left _ hq
    obtain ⟨a, a', x, y, b, b', rfl, rfl, rfl, e1, e2, e3⟩ :=
      tp_data hl hd hv hw h1 (m _ (by simp [verP]))
    have q0 := e3 (0, 0) (m _ (by simp [verP]))
    have q1 := e3 (2, 0) (m _ (by simp [verP]))
    have q2 := e3 (0, 2) (m _ (by simp [verP]))
    simp only [zero_mul, add_zero] at q0 q1 q2
    have hTc : T.card = k - 3 := by
      have h5 : S.card = (verP ∪ T).card := by rw [h1, card_tp hd]
      have h6 : Disjoint verP T := disjoint_of_subset_right hT (by decide)
      rw [card_union_of_disjoint h6, hk] at h5
      have h7 : verP.card = 3 := by decide
      omega
    refine ⟨verP ∪ T, mem_image_of_mem _ (mem_powersetCard.2 ⟨hT, hTc⟩), a, a', x, y, b, b', h1, e1,
      mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by simp only; omega),
        mem_range.2 (by simp only; omega)⟩, e2⟩,
      mem_filter.2 ⟨mem_range.2 (by simp only; omega), fun h5 h6 => ?_⟩, q0.2, ?_⟩
    · exact hQ (by simpa using h5) (by simpa using h6)
    · split_ifs with h'
      · simpa using q1.2
      · simpa using q2.2

end Lax219221Proofs
