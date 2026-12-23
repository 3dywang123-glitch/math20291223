import Lax219221.HoleNumbers
import Lax219221.LatticePolygons
import Lax219221.PerturbedGrid
import Lax219221.PointSets
import Lax219221.Position
import Lax219221.Signatures
import Lax219221Proofs.Geo
import Lax219221Proofs.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field

/-!
# The perturbed grid

The grid has `K` columns and `L` rows. The point `(x, y)` is moved to `(x + ε' F_τ'(y), y + ε F_τ(x))`,
where `δ` is small, `ε` is small in terms of `δ`, and `ε'` is small in terms of `δ` and `ε`. `Pert`
collects the properties of the perturbed grid which are used later on.
-/

namespace Lax219221Proofs

open Lax219221.LatticePolygons Lax219221.Position Lax219221.Signatures
open Lax219221.HoleNumbers (h)
open Lax219221.PerturbedGrid (grid pert points ForSmall cr)
open Lax219221.PointSets (Plane GeneralPosition)
open Finset Filter Topology

theorem mem_grid {K L : ℕ} {A : ℤ × ℤ} :
    A ∈ grid K L ↔ (0 ≤ A.1 ∧ A.1 < K) ∧ (0 ≤ A.2 ∧ A.2 < L) := by
  simp [grid, mem_product]

/-- What we need to know about the perturbed grid. -/
structure Pert (K L : ℕ) (τ τ' : Signature) (π : ℤ × ℤ → Plane) : Prop where
  pos : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, 0 < o A B C → 0 < cr (π A) (π B) (π C)
  above : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, o A B C = 0 → A.1 < B.1 → B.1 < C.1 →
    Above .F τ A.1 B.1 C.1 → 0 < cr (π A) (π C) (π B)
  below : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, o A B C = 0 → A.1 < B.1 → B.1 < C.1 →
    Below .F τ A.1 B.1 C.1 → 0 < cr (π A) (π B) (π C)
  above' : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, A.1 = B.1 → B.1 = C.1 → A.2 < B.2 →
    B.2 < C.2 → Above .F τ' A.2 B.2 C.2 → 0 < cr (π A) (π C) (π B)
  below' : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, A.1 = B.1 → B.1 = C.1 → A.2 < B.2 →
    B.2 < C.2 → Below .F τ' A.2 B.2 C.2 → 0 < cr (π A) (π B) (π C)
  mono : ∀ A ∈ grid K L, ∀ B ∈ grid K L, A.1 < B.1 → π A 0 < π B 0
  mono' : ∀ A ∈ grid K L, ∀ B ∈ grid K L, A.1 = B.1 → A.2 < B.2 → π A 1 < π B 1

/-- `P ε ε'` holds if `ε > 0` is small and `ε' > 0` is small in terms of `ε`. -/
def Ev (P : ℝ → ℝ → Prop) : Prop := ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ ε' in 𝓝[>] (0 : ℝ), P ε ε'

theorem Ev.and {P Q : ℝ → ℝ → Prop} (h : Ev P) (h' : Ev Q) : Ev fun a b => P a b ∧ Q a b := by
  unfold Ev at *
  filter_upwards [h, h'] with a h1 h2 using h1.and h2

theorem Ev.all {ι : Type*} {s : Finset ι} {P : ι → ℝ → ℝ → Prop} (h : ∀ i ∈ s, Ev (P i)) :
    Ev fun a b => ∀ i ∈ s, P i a b := by
  unfold Ev at *
  rw [← eventually_all_finset] at h
  filter_upwards [h] with a h1 using (eventually_all_finset s).2 h1

theorem Ev.imp {p : Prop} {P : ℝ → ℝ → Prop} (h : p → Ev P) : Ev fun a b => p → P a b := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simp [hp, Ev]

theorem Ev.mono {P Q : ℝ → ℝ → Prop} (h : Ev P) (h' : ∀ a b, P a b → Q a b) : Ev Q := by
  unfold Ev at *
  filter_upwards [h] with a h1
  filter_upwards [h1] with b h2 using h' a b h2

theorem forSmall_and {P Q : ℝ → ℝ → ℝ → Prop} (h : ForSmall P) (h' : ForSmall Q) :
    ForSmall fun a b c => P a b c ∧ Q a b c := by
  unfold ForSmall at *
  filter_upwards [h, h'] with a h1 h2 using Ev.and h1 h2

theorem forSmall_mono {P Q : ℝ → ℝ → ℝ → Prop} (h : ForSmall P)
    (h' : ∀ a b c, P a b c → Q a b c) : ForSmall Q := by
  unfold ForSmall at *
  filter_upwards [h] with a h1 using Ev.mono h1 (h' a)

theorem forSmall_exists {P : ℝ → ℝ → ℝ → Prop} (h : ForSmall P) : ∃ a b c, P a b c := by
  obtain ⟨a, ha⟩ := Eventually.exists h
  obtain ⟨b, hb⟩ := ha.exists
  obtain ⟨c, hc⟩ := hb.exists
  exact ⟨a, b, c, hc⟩

theorem ev_pos {p q : ℝ} (hp : 0 < p) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p + t * q := by
  have h : Tendsto (fun t : ℝ => p + t * q) (𝓝 0) (𝓝 (p + 0 * q)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
  rw [zero_mul, add_zero] at h
  exact (h.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds

/-- The numbers `δ` for which the positions on the graph over `0, …, N` are described by "above". -/
theorem small_delta (N : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ * (12 * (N : ℝ) + 2) ≤ 1 := by
  have h : (0 : ℝ) < 1 / (12 * (N : ℝ) + 2) := by positivity
  filter_upwards [Ioo_mem_nhdsGT h] with δ hδ
  exact ⟨hδ.1, (le_div_iff₀ (by positivity)).1 hδ.2.le⟩

theorem lp_zero (A : ℤ × ℤ) : lp A 0 = A.1 := by simp [lp]

theorem lp_one (A : ℤ × ℤ) : lp A 1 = A.2 := by simp [lp]

theorem pert_zero (τ τ' : Signature) (δ ε ε' : ℝ) (A : ℤ × ℤ) :
    pert τ τ' δ ε ε' A 0 = (A.1 : ℝ) + ε' * fn .F τ' δ A.2 := by simp [pert]

theorem pert_one (τ τ' : Signature) (δ ε ε' : ℝ) (A : ℤ × ℤ) :
    pert τ τ' δ ε ε' A 1 = (A.2 : ℝ) + ε * fn .F τ δ A.1 := by simp [pert]

theorem cr_pert (τ τ' : Signature) (δ ε ε' : ℝ) (A B C : ℤ × ℤ) :
    cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) =
      ((o A B C : ℤ) : ℝ) + ε * (((B.1 : ℝ) - A.1) * (fn .F τ δ C.1 - fn .F τ δ A.1) -
          ((C.1 : ℝ) - A.1) * (fn .F τ δ B.1 - fn .F τ δ A.1)) +
        ε' * ((((C.2 : ℝ) - A.2) * (fn .F τ' δ B.2 - fn .F τ' δ A.2) -
          ((B.2 : ℝ) - A.2) * (fn .F τ' δ C.2 - fn .F τ' δ A.2)) +
          ε * ((fn .F τ' δ B.2 - fn .F τ' δ A.2) * (fn .F τ δ C.1 - fn .F τ δ A.1) -
            (fn .F τ δ B.1 - fn .F τ δ A.1) * (fn .F τ' δ C.2 - fn .F τ' δ A.2))) := by
  simp only [cr, pert_zero, pert_one, o]
  push_cast
  ring

/-- The sign of the first order term. -/
theorem first_order {τ : Signature} {δ : ℝ} {N : ℕ} (h0 : 0 < δ) (hδ : δ * (12 * (N : ℝ) + 2) ≤ 1)
    {i k j : ℤ} (hi : 0 ≤ i) (h1 : i < k) (h2 : k < j) (hj : j < N) :
    (Above .F τ i k j → 0 < -(((k : ℝ) - i) * (fn .F τ δ j - fn .F τ δ i) -
        ((j : ℝ) - i) * (fn .F τ δ k - fn .F τ δ i))) ∧
      (Below .F τ i k j → 0 < ((k : ℝ) - i) * (fn .F τ δ j - fn .F τ δ i) -
        ((j : ℝ) - i) * (fn .F τ δ k - fn .F τ δ i)) := by
  have e1 : (0 : ℝ) ≤ i := by exact_mod_cast hi
  have e2 : (j : ℝ) ≤ N := by exact_mod_cast hj.le
  obtain ⟨p, q⟩ := rAbove_iff (K := .F) (τ := τ) h1 h2 h0
    (le_trans (mul_le_mul_of_nonneg_left (by linarith) h0.le) hδ)
  constructor
  · intro h
    have := p.2 h
    unfold RAbove at this; linarith
  · intro h
    have := q.2 h
    unfold RBelow at this; linarith

/-- Three points which do not lie on a line. -/
theorem ev_of_pos (τ τ' : Signature) (δ : ℝ) {A B C : ℤ × ℤ} (h : 0 < o A B C) :
    Ev fun ε ε' => 0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) := by
  simp only [Ev, cr_pert]
  have h' : (0 : ℝ) < ((o A B C : ℤ) : ℝ) := by exact_mod_cast h
  filter_upwards [ev_pos h'] with ε hε using ev_pos hε

/-- Three points on a line: the terms of first order in `ε`. -/
theorem ev_of_line (τ τ' : Signature) (δ : ℝ) {A B C : ℤ × ℤ} (h : o A B C = 0)
    (h' : 0 < ((B.1 : ℝ) - A.1) * (fn .F τ δ C.1 - fn .F τ δ A.1) -
      ((C.1 : ℝ) - A.1) * (fn .F τ δ B.1 - fn .F τ δ A.1)) :
    Ev fun ε ε' => 0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) := by
  simp only [Ev, cr_pert, h, Int.cast_zero, zero_add]
  filter_upwards [self_mem_nhdsWithin] with ε hε using ev_pos (mul_pos hε h')

/-- Three points on a vertical line: the terms of first order in `ε'`. -/
theorem ev_of_column (τ τ' : Signature) (δ : ℝ) {A B C : ℤ × ℤ} (h1 : A.1 = B.1) (h2 : B.1 = C.1)
    (h' : 0 < ((C.2 : ℝ) - A.2) * (fn .F τ' δ B.2 - fn .F τ' δ A.2) -
      ((B.2 : ℝ) - A.2) * (fn .F τ' δ C.2 - fn .F τ' δ A.2)) :
    Ev fun ε ε' => 0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) := by
  have h : o A B C = 0 := by simp [o, ← h1, ← h2]
  simp only [Ev, cr_pert, h, ← h2, ← h1, Int.cast_zero, zero_add, sub_self, zero_mul, mul_zero,
    add_zero]
  filter_upwards with ε
  filter_upwards [self_mem_nhdsWithin] with ε' hε' using mul_pos hε' h'

/--
---
conclusion: Lax219221.PerturbedGrid.orientation
---
The orientation is a positive integer, up to terms which tend to $0$ for $\varepsilon,\varepsilon'\to0$.
-/
theorem orientation_proof (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
    ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, 0 < o A B C →
      0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) :=
  Eventually.of_forall fun δ => Ev.all fun _ _ => Ev.all fun _ _ => Ev.all fun _ _ =>
    Ev.imp fun h => ev_of_pos τ τ' δ h

/--
---
conclusion: Lax219221.PerturbedGrid.position
---
The orientation of the three points is $\varepsilon$ times the determinant which describes the position of the middle one with respect
to $F_\tau$, up to terms with the factor $\varepsilon'$.
-/
theorem position_proof (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
    ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, o A B C = 0 → A.1 < B.1 → B.1 < C.1 →
      (0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' C) (pert τ τ' δ ε ε' B) ↔
        Above .F τ A.1 B.1 C.1) ∧
      (0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) ↔
        Below .F τ A.1 B.1 C.1) := by
  unfold ForSmall
  filter_upwards [small_delta K] with δ hδ
  refine Ev.all fun A hA => Ev.all fun B _ => Ev.all fun C hC => Ev.imp fun h =>
    Ev.imp fun h1 => Ev.imp fun h2 => ?_
  have h3 := first_order (τ := τ) hδ.1 hδ.2 (mem_grid.1 hA).1.1 h1 h2 (mem_grid.1 hC).1.2
  rcases above_or_below .F τ h1 h2 with h4 | h4
  · refine Ev.mono (ev_of_line τ τ' δ (A := A) (B := C) (C := B) (by unfold o at *; linarith)
      (by have := h3.1 h4; linarith)) fun ε ε' h5 => ⟨iff_of_true h5 h4, iff_of_false ?_ ?_⟩
    · rw [cr_swap'] at h5; linarith
    · exact fun h6 => h4.asymm h6
  · refine Ev.mono (ev_of_line τ τ' δ h (h3.2 h4)) fun ε ε' h5 =>
      ⟨iff_of_false ?_ fun h6 => h6.asymm h4, iff_of_true h5 h4⟩
    rw [cr_swap']; linarith

/--
---
conclusion: Lax219221.PerturbedGrid.position_vertical
---
For points on a vertical line the orientation is $\varepsilon'$ times the determinant which describes the position of the middle one
with respect to $F_{\tau'}$.
-/
theorem position_vertical_proof (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
    ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, A.1 = B.1 → B.1 = C.1 → A.2 < B.2 →
      B.2 < C.2 →
      (0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' B) (pert τ τ' δ ε ε' C) ↔
        Above .F τ' A.2 B.2 C.2) ∧
      (0 < cr (pert τ τ' δ ε ε' A) (pert τ τ' δ ε ε' C) (pert τ τ' δ ε ε' B) ↔
        Below .F τ' A.2 B.2 C.2) := by
  unfold ForSmall
  filter_upwards [small_delta L] with δ hδ
  refine Ev.all fun A hA => Ev.all fun B _ => Ev.all fun C hC => Ev.imp fun e1 =>
    Ev.imp fun e2 => Ev.imp fun h1 => Ev.imp fun h2 => ?_
  have h3 := first_order (τ := τ') hδ.1 hδ.2 (mem_grid.1 hA).2.1 h1 h2 (mem_grid.1 hC).2.2
  rcases above_or_below .F τ' h1 h2 with h4 | h4
  · refine Ev.mono (ev_of_column τ τ' δ e1 e2 (by have := h3.1 h4; linarith)) fun ε ε' h5 =>
      ⟨iff_of_true h5 h4, iff_of_false ?_ fun h6 => h4.asymm h6⟩
    rw [cr_swap']; linarith
  · refine Ev.mono (ev_of_column τ τ' δ (A := A) (B := C) (C := B) (e1.trans e2) e2.symm
      (by have := h3.2 h4; linarith)) fun ε ε' h5 =>
        ⟨iff_of_false ?_ fun h6 => h6.asymm h4, iff_of_true h5 h4⟩
    rw [cr_swap'] at h5; linarith

/--
---
conclusion: Lax219221.PerturbedGrid.moved_little
---
For a fixed $\delta$ the displacements are constant multiples of $\varepsilon$ and $\varepsilon'$.
-/
theorem moved_little_proof (K L : ℕ) (τ τ' : Signature) {η : ℝ} (hη : 0 < η) :
    ForSmall fun δ ε ε' => ∀ A ∈ grid K L, dist (pert τ τ' δ ε ε' A) (lp A) < η := by
  refine Eventually.of_forall fun δ => Ev.all fun A _ => ?_
  have hη' : 0 < η / 2 := by positivity
  have h : Ev fun ε ε' => |ε * fn .F τ δ A.1| < η / 2 ∧ |ε' * fn .F τ' δ A.2| < η / 2 := by
    unfold Ev
    filter_upwards [ev_pos (q := fn .F τ δ A.1) hη', ev_pos (q := -fn .F τ δ A.1) hη'] with ε h1 h2
    filter_upwards [ev_pos (q := fn .F τ' δ A.2) hη',
      ev_pos (q := -fn .F τ' δ A.2) hη'] with ε' h3 h4
    rw [abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine Ev.mono h fun ε ε' h' => ?_
  have h1 := sq_lt_sq' (abs_lt.1 h'.1).1 (abs_lt.1 h'.1).2
  have h2 := sq_lt_sq' (abs_lt.1 h'.2).1 (abs_lt.1 h'.2).2
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hη, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, pert_zero, pert_one, lp_zero, lp_one, add_sub_cancel_left, add_sub_cancel_left]
  nlinarith

theorem abs_sub_le_dist (p q : Plane) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (p - q) i

/-- The perturbed grid of the paper has the properties in `Pert`. In this structure the vertical lines
are described from the other side, so the signature `τ'` is replaced by `-τ'`. -/
theorem forSmall_pert (K L : ℕ) (τ τ' : Signature) :
    ForSmall fun δ ε ε' => Pert K L τ τ'.neg (pert τ τ' δ ε ε') := by
  refine forSmall_mono (forSmall_and (Lax219221.PerturbedGrid.orientation K L τ τ')
    (forSmall_and (Lax219221.PerturbedGrid.position K L τ τ')
      (forSmall_and (Lax219221.PerturbedGrid.position_vertical K L τ τ')
        (Lax219221.PerturbedGrid.moved_little K L τ τ' one_half_pos)))) ?_
  rintro δ ε ε' ⟨h1, h2, h3, h4⟩
  have near : ∀ A ∈ grid K L, ∀ i, |pert τ τ' δ ε ε' A i - lp A i| < 1 / 2 := fun A hA i =>
    (abs_sub_le_dist _ _ i).trans_lt (h4 A hA)
  refine ⟨h1, fun A hA B hB C hC e a b h => ((h2 A hA B hB C hC e a b).1).2 h,
    fun A hA B hB C hC e a b h => ((h2 A hA B hB C hC e a b).2).2 h,
    fun A hA B hB C hC e e' a b h => ((h3 A hA B hB C hC e e' a b).2).2 ((above_neg .F τ').1 h),
    fun A hA B hB C hC e e' a b h => ((h3 A hA B hB C hC e e' a b).1).2 ((below_neg .F τ').1 h),
    fun A hA B hB h => ?_, fun A hA B hB _ h => ?_⟩
  · have a := abs_lt.1 (near A hA 0)
    have b := abs_lt.1 (near B hB 0)
    rw [lp_zero] at a b
    have : (A.1 : ℝ) + 1 ≤ B.1 := by exact_mod_cast h
    linarith
  · have a := abs_lt.1 (near A hA 1)
    have b := abs_lt.1 (near B hB 1)
    rw [lp_one] at a b
    have : (A.2 : ℝ) + 1 ≤ B.2 := by exact_mod_cast h
    linarith

/-- The perturbed grid exists, and the points are moved as little as we like. -/
theorem exists_pert_small (K L : ℕ) (τ τ' : Signature) {η : ℝ} (hη : 0 < η) :
    ∃ π : ℤ × ℤ → Plane, Pert K L τ τ' π ∧
      ∀ A ∈ grid K L, |π A 0 - A.1| < η ∧ |π A 1 - A.2| < η := by
  obtain ⟨δ, ε, ε', h1, h2⟩ := forSmall_exists (forSmall_and (forSmall_pert K L τ τ'.neg)
    (Lax219221.PerturbedGrid.moved_little K L τ τ'.neg hη))
  rw [Signature.neg_neg'] at h1
  refine ⟨pert τ τ'.neg δ ε ε', h1, fun A hA => ⟨?_, ?_⟩⟩
  · have := (abs_sub_le_dist (pert τ τ'.neg δ ε ε' A) (lp A) 0).trans_lt (h2 A hA)
    rwa [lp_zero] at this
  · have := (abs_sub_le_dist (pert τ τ'.neg δ ε ε' A) (lp A) 1).trans_lt (h2 A hA)
    rwa [lp_one] at this

namespace Pert

variable {K L : ℕ} {τ τ' : Signature} {π : ℤ × ℤ → Plane}

/-- Different points of the grid remain different. -/
theorem inj (h : Pert K L τ τ' π) {A B : ℤ × ℤ} (hA : A ∈ grid K L) (hB : B ∈ grid K L)
    (hAB : π A = π B) : A = B := by
  rcases lt_trichotomy A.1 B.1 with h1 | h1 | h1
  · have := h.mono A hA B hB h1; rw [hAB] at this; exact absurd this (lt_irrefl _)
  · rcases lt_trichotomy A.2 B.2 with h2 | h2 | h2
    · have := h.mono' A hA B hB h1 h2; rw [hAB] at this; exact absurd this (lt_irrefl _)
    · exact Prod.ext h1 h2
    · have := h.mono' B hB A hA h1.symm h2; rw [hAB] at this; exact absurd this (lt_irrefl _)
  · have := h.mono B hB A hA h1; rw [hAB] at this; exact absurd this (lt_irrefl _)

/-- No three points are collinear. -/
theorem ne_zero (h : Pert K L τ τ' π) {A B C : ℤ × ℤ} (hA : A ∈ grid K L) (hB : B ∈ grid K L)
    (hC : C ∈ grid K L) (h1 : A ≠ B) (h2 : A ≠ C) (h3 : B ≠ C) : cr (π A) (π B) (π C) ≠ 0 := by
  -- three points in lexicographic order
  have key : ∀ A ∈ grid K L, ∀ B ∈ grid K L, ∀ C ∈ grid K L, o A B C = 0 →
      (A.1 < B.1 ∨ A.1 = B.1 ∧ A.2 < B.2) → (B.1 < C.1 ∨ B.1 = C.1 ∧ B.2 < C.2) →
      cr (π A) (π B) (π C) ≠ 0 := by
    intro A hA B hB C hC h0 h1 h2
    have e : ∀ x y : ℤ, 0 < x → x * y = 0 → y = 0 := fun x y hx hxy =>
      (mul_eq_zero.1 hxy).resolve_left hx.ne'
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · rcases above_or_below .F τ h1 h2 with h3 | h3
      · have := h.above A hA B hB C hC h0 h1 h2 h3
        rw [cr_swap'] at this; linarith
      · exact (h.below A hA B hB C hC h0 h1 h2 h3).ne'
    · have := e (B.1 - A.1) (C.2 - B.2) (by omega) (by unfold o at h0; rw [← h2] at h0; linarith)
      omega
    · have := e (B.2 - A.2) (C.1 - A.1) (by omega) (by
        unfold o at h0; rw [h1] at h0 ⊢; linarith)
      omega
    · rcases above_or_below .F τ' h1' h2' with h3 | h3
      · have := h.above' A hA B hB C hC h1 h2 h1' h2' h3
        rw [cr_swap'] at this; linarith
      · exact (h.below' A hA B hB C hC h1 h2 h1' h2' h3).ne'
  have tri : ∀ A B : ℤ × ℤ, A ≠ B → (A.1 < B.1 ∨ A.1 = B.1 ∧ A.2 < B.2) ∨
      (B.1 < A.1 ∨ B.1 = A.1 ∧ B.2 < A.2) := by
    intro A B hne
    by_contra hc
    apply hne
    apply Prod.ext <;> omega
  rcases lt_trichotomy (o A B C) 0 with h0 | h0 | h0
  · have := h.pos A hA C hC B hB (by unfold o at *; linarith)
    rw [cr_swap'] at this; linarith
  · have r1 : cr (π B) (π C) (π A) = cr (π A) (π B) (π C) := cr_rot _ _ _
    have r2 : cr (π C) (π A) (π B) = cr (π A) (π B) (π C) := by rw [← cr_rot, ← r1]
    have r3 : cr (π B) (π A) (π C) = -cr (π A) (π B) (π C) := cr_swap _ _ _
    have r4 : cr (π A) (π C) (π B) = -cr (π A) (π B) (π C) := cr_swap' _ _ _
    have r5 : cr (π C) (π B) (π A) = -cr (π A) (π B) (π C) := by rw [cr_swap, r1]
    have o1 : o B C A = 0 := by unfold o at *; linarith
    have o2 : o C A B = 0 := by unfold o at *; linarith
    have o3 : o B A C = 0 := by unfold o at *; linarith
    have o4 : o A C B = 0 := by unfold o at *; linarith
    have o5 : o C B A = 0 := by unfold o at *; linarith
    rcases tri A B h1 with a | a <;> rcases tri A C h2 with b | b <;> rcases tri B C h3 with c | c
    · exact key A hA B hB C hC h0 a c
    · have := key A hA C hC B hB o4 b c
      rw [r4] at this; exact neg_ne_zero.1 this
    · exfalso; omega
    · have := key C hC A hA B hB o2 b a
      rwa [r2] at this
    · have := key B hB A hA C hC o3 a b
      rw [r3] at this; exact neg_ne_zero.1 this
    · exfalso; omega
    · have := key B hB C hC A hA o1 c b
      rwa [r1] at this
    · have := key C hC B hB A hA o5 c a
      rw [r5] at this; exact neg_ne_zero.1 this
  · exact (h.pos A hA B hB C hC h0).ne'

/-- The set of the perturbed points. -/
theorem generalPosition (h : Pert K L τ τ' π) :
    GeneralPosition ((grid K L).image π) := by
  intro a ha b hb c hc h1 h2 h3 hcol
  obtain ⟨A, hA, rfl⟩ := mem_image.1 ha
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hb
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hc
  exact h.ne_zero hA hB hC (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
    (fun e => h3 (by rw [e])) (cr_eq_zero hcol)

end Pert

/--
---
conclusion: Lax219221.PerturbedGrid.generalPosition
---
Three points which are not on a line keep their orientation. For three points on a line the statement follows from the
fact that the points of the graphs of $F_\tau$ and $F_{\tau'}$ are in general position.
-/
theorem generalPosition_proof (K L : ℕ) (τ τ' : Signature) : ForSmall fun δ ε ε' =>
    GeneralPosition (points K L τ τ' δ ε ε') ∧ (points K L τ τ' δ ε ε').card = K * L := by
  refine forSmall_mono (forSmall_pert K L τ τ') fun δ ε ε' h => ⟨h.generalPosition, ?_⟩
  unfold points
  rw [card_image_of_injOn fun a ha b hb hab => h.inj ha hb hab]
  simp [grid]

end Lax219221Proofs
