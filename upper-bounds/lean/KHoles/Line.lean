import KHoles.Hole
import KHoles.Coeffs

/-!
# Holes on a lattice line

The points of a lattice line `P + i v`, `v = (a, b)`, `a = 2^r (2 n + 1) > 0`, are displaced like
the points `(i, F_τ(x + i a))`; see (8) in the paper. Here the holes among these points are
counted, and the average of their number over the residues of `x` and `n` is computed.
-/

namespace KHoles

open Finset Polynomial

theorem lexPos_mul {d e : ℕ → ℤ} {a : ℤ} (ha : 0 < a) (h' : ∀ n, d n = a * e n) :
    LexPos d ↔ LexPos e := by
  refine exists_congr fun n => ?_
  refine and_congr (forall₂_congr fun m _ => ?_) ?_
  · rw [h', mul_eq_zero, or_iff_right ha.ne']
  · rw [h', mul_pos_iff_of_pos_left ha]

/-- Equation (9): on a lattice line the function has type `K` or `K.next`, according to the parity
of `r = v₂(a)`. -/
theorem above_line (K : Kind) (τ : Signature) (x : ℤ) (r : ℕ) {n : ℤ} (hn : 0 ≤ n) (i k j : ℤ) :
    Above K τ (x + i * (2 ^ r * (2 * n + 1))) (x + k * (2 ^ r * (2 * n + 1)))
      (x + j * (2 ^ r * (2 * n + 1))) ↔ Above (Kind.next^[r] K) (τ.restrict x r n) i k j := by
  induction r generalizing K τ x with
  | zero =>
    refine lexPos_mul (a := 2 * n + 1) (by omega) fun m => ?_
    have e : ∀ i, coeff (τ.restrict x 0 n) K m i =
        coeff τ K m (x + i * (2 ^ 0 * (2 * n + 1))) := fun i => by
      cases K <;> cases m <;> simp [coeff, Signature.restrict]
    simp only [Function.iterate_zero, id, D, e]; ring
  | succ r ih =>
    have e : τ.restrict x (r + 1) n = (τ.half x).restrict 0 r n := by
      ext l i
      simp only [Signature.restrict, Signature.half_s]
      rw [show r + 1 + l = r + l + 1 by ring]; congr 1; rw [pow_succ]; ring
    have e2 : ∀ i : ℤ, x + i * (2 ^ (r + 1) * (2 * n + 1)) =
        x + 2 * (0 + i * (2 ^ r * (2 * n + 1))) := fun i => by rw [pow_succ]; ring
    rw [e, Function.iterate_succ_apply, ← ih, e2, e2, e2, above_half]

theorem below_line (K : Kind) (τ : Signature) (x : ℤ) (r : ℕ) {n : ℤ} (hn : 0 ≤ n) (i k j : ℤ) :
    Below K τ (x + i * (2 ^ r * (2 * n + 1))) (x + k * (2 ^ r * (2 * n + 1)))
      (x + j * (2 ^ r * (2 * n + 1))) ↔ Below (Kind.next^[r] K) (τ.restrict x r n) i k j := by
  rw [← above_neg, above_line K τ.neg x r hn, ← above_neg]; rfl

/-- The displacements on a lattice line, for all sufficiently small `δ > 0`. -/
theorem agree_line (K : Kind) (τ : Signature) (x : ℤ) (r : ℕ) {n : ℤ} (hn : 0 ≤ n) {t : ℤ} {δ : ℝ}
    (h0 : 0 < δ) (hδ : δ * (12 * ((t * (2 ^ r * (2 * n + 1)) : ℤ) : ℝ) + 2) ≤ 1) :
    Agree (Kind.next^[r] K) (τ.restrict x r n)
      (fun i => fn K τ δ (x + i * (2 ^ r * (2 * n + 1)))) t := by
  intro i k j h1 h2 h3 h4
  have ha : (0 : ℤ) < 2 ^ r * (2 * n + 1) := mul_pos (by positivity) (by omega)
  rw [← above_line K τ x r hn, ← below_line K τ x r hn]
  generalize (2 : ℤ) ^ r * (2 * n + 1) = a at *
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have l1 : x + i * a < x + k * a := by nlinarith
  have l2 : x + k * a < x + j * a := by nlinarith
  have l3 : (((x + j * a : ℤ) : ℝ) - ((x + i * a : ℤ) : ℝ)) ≤ ((t * a : ℤ) : ℝ) := by
    have : (x + j * a) - (x + i * a) ≤ t * a := by nlinarith
    exact_mod_cast this
  obtain ⟨p, q⟩ := rAbove_iff (K := K) (τ := τ) l1 l2 h0
    (le_trans (mul_le_mul_of_nonneg_left (by linarith) h0.le) hδ)
  rw [← p, ← q]
  unfold RAbove RBelow
  push_cast
  constructor
  · rw [← mul_lt_mul_iff_right₀ ha']; constructor <;> intro h <;> linarith
  · rw [← mul_lt_mul_iff_right₀ ha']; constructor <;> intro h <;> linarith

/-- The number of `(k+2)`-holes, among the displaced points of a lattice line, whose first and
last points are the points `0` and `t` of the line. -/
theorem card_line_holes (τ : Signature) (x : ℤ) (r : ℕ) {n : ℤ} (hn : 0 ≤ n) {t : ℤ} (ht : 0 < t)
    {δ : ℝ} (h0 : 0 < δ) (hδ : δ * (12 * ((t * (2 ^ r * (2 * n + 1)) : ℤ) : ℝ) + 2) ≤ 1) (k : ℕ) :
    (((holes (fun i => fn .F τ δ (x + i * (2 ^ r * (2 * n + 1)))) t).filter
      fun H => H.card = k + 2).card : ℚ) =
      (P (Kind.next^[r] .F) (τ.restrict x r n) t).coeff k :=
  card_holes (agree_line .F τ x r hn h0 hδ) ht k

theorem next_iterate (r : ℕ) : Kind.next^[r] .F = if r % 2 = 0 then .F else .G := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl

/-- Equation (15): the average of `U_t L_t` over the lattice lines with `v₂(a) = r`. The number
`x = c + 2^r y` runs through a residue class modulo `2^r`, and the average is the same for each of
these classes. -/
theorem line_average (τ : Signature) (r : ℕ) (c : ℤ) {t : ℕ} (ht : 0 < t) :
    Mean₂ (fun y n => P (Kind.next^[r] .F) (τ.restrict (c + 2 ^ r * y) r n) t)
      (Avg (if r % 2 = 0 then .F else .G) t) := by
  rw [next_iterate]
  refine (hasAvg_Avg _ ht (τ.restrict c r 0)).congr fun y n => ?_
  congr 1
  ext l i
  rw [line_s]
  simp only [Signature.restrict]
  congr 1; ring

end KHoles
