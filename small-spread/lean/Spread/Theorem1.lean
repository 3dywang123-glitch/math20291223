import Spread.Examples
import Spread.Harborth
import Spread.SmallSpread

/-!
# Theorem 1 and its consequences

The results on 5-holes do not depend on any assumption: Harborth's theorem is proved in
`Harborth.lean`. The theorem of Heule and Scheucher (every set of 30 points in general position has a
6-hole) is quoted in the paper. It is not proved here, but appears as the explicit assumption
`heule_scheucher` in the statements on 6-holes. In `theorem_3` the assumption `hex` stands for the
existence theorems on coloured sets which the paper quotes. For two colours it is proved here
(`exists_monochromatic`), so that `theorem_3_two_colours` does not depend on any assumption.
-/

open Real

namespace Spread

/-- Theorem 9 for `k`-holes: if every set of `g` points has a `k`-hole, then every set of `n`
points with spread `Δ` has at least `⌊n / g⌋⁴ / (4 π² n Δ²)` of them. -/
theorem numHoles_ge {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g)
    (hex : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = g → ∃ H, IsHole k Q H)
    {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles k P := by
  have h := theorem_9 (holes k hk) (holes_isOfType hk hg hex) hP
  rw [Nat.cast_one, one_mul] at h
  exact h

/-- The part of Theorem 1 which concerns 5-holes. It does not depend on any assumption. -/
theorem theorem_1_pentagons {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 5 P :=
  numHoles_ge (by norm_num) (by norm_num) (fun _ hQ h => harborth hQ h) hP

/-- **Theorem 1.** Let `P` be a set of `n` points in general position with spread `Δ`. Then
`X₅(P) ≥ ⌊n / 10⌋⁴ / (4 π² n Δ²)` and `X₆(P) ≥ ⌊n / 30⌋⁴ / (4 π² n Δ²)`. -/
theorem theorem_1
    (heule_scheucher : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = 30 → ∃ H, IsHole 6 Q H)
    {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 5 P ∧
      ((P.card / 30 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 6 P :=
  ⟨theorem_1_pentagons hP,
    numHoles_ge (by norm_num) (by norm_num) heule_scheucher hP⟩

lemma dense_aux {n m K Δ α : ℝ} (hn : 0 < n) (hK : 0 < K) (hnm : n ≤ K * m) (hΔ : 0 < Δ)
    (h : Δ ≤ α * √n) :
    1 / (4 * π ^ 2 * K ^ 4 * (α ^ 2 + 1)) * n ^ 2 ≤ m ^ 4 / (4 * π ^ 2 * n * Δ ^ 2) := by
  have hπ := pi_pos
  have h1 : Δ ^ 2 ≤ α ^ 2 * n := by
    calc Δ ^ 2 ≤ (α * √n) ^ 2 := pow_le_pow_left₀ hΔ.le h 2
      _ = α ^ 2 * n := by rw [mul_pow, sq_sqrt hn.le]
  have h2 : n ^ 4 ≤ K ^ 4 * m ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hn.le hnm 4
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc n ^ 2 * (4 * π ^ 2 * n * Δ ^ 2) ≤ n ^ 2 * (4 * π ^ 2 * n * (α ^ 2 * n)) := by gcongr
    _ = 4 * π ^ 2 * α ^ 2 * n ^ 4 := by ring
    _ ≤ 4 * π ^ 2 * (α ^ 2 + 1) * (K ^ 4 * m ^ 4) := by
        gcongr
        linarith
    _ = m ^ 4 * (4 * π ^ 2 * K ^ 4 * (α ^ 2 + 1)) := by ring

/-- The lower bound in Corollary 2 (a): for every `α` there is an `ε > 0` such that every
`α`-dense set of `n ≥ 30` points has at least `ε n²` `5`-holes and at least `ε n²` `6`-holes. -/
theorem dense_sets
    (heule_scheucher : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = 30 → ∃ H, IsHole 6 Q H)
    (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Finset Plane, GeneralPosition P → 30 ≤ P.card →
      spread P ≤ α * √P.card →
        ε * (P.card : ℝ) ^ 2 ≤ numHoles 5 P ∧ ε * (P.card : ℝ) ^ 2 ≤ numHoles 6 P := by
  refine ⟨1 / (4 * π ^ 2 * 60 ^ 4 * (α ^ 2 + 1)), by positivity, fun P hP hcard hα => ?_⟩
  have hn : (0 : ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hΔ : 0 < spread P := div_pos (diam_pos (by omega)) (minDist_pos (by omega))
  have h5 : (P.card : ℝ) ≤ 60 * ((P.card / 10 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : P.card ≤ 60 * (P.card / 10))
  have h6 : (P.card : ℝ) ≤ 60 * ((P.card / 30 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : P.card ≤ 60 * (P.card / 30))
  obtain ⟨h7, h8⟩ := theorem_1 heule_scheucher hP
  exact ⟨(dense_aux hn (by norm_num) h5 hΔ hα).trans h7,
    (dense_aux hn (by norm_num) h6 hΔ hα).trans h8⟩

/-- The part of `dense_sets` which concerns 5-holes. It does not depend on any assumption. -/
theorem dense_sets_pentagons (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Finset Plane, GeneralPosition P → 10 ≤ P.card →
      spread P ≤ α * √P.card → ε * (P.card : ℝ) ^ 2 ≤ numHoles 5 P := by
  refine ⟨1 / (4 * π ^ 2 * 60 ^ 4 * (α ^ 2 + 1)), by positivity, fun P hP hcard hα => ?_⟩
  have hn : (0 : ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hΔ : 0 < spread P := div_pos (diam_pos (by omega)) (minDist_pos (by omega))
  have h5 : (P.card : ℝ) ≤ 60 * ((P.card / 10 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : P.card ≤ 60 * (P.card / 10))
  exact (dense_aux hn (by norm_num) h5 hΔ hα).trans (theorem_1_pentagons hP)

/-- **Theorem 3.** Let the points of the plane be coloured by `χ`. If every set of `g` points
determines a monochromatic triangle with at most `s` interior points, then every set of `n` points
with spread `Δ` determines at least `⌊n / g⌋⁴ / (4 π² n Δ²)` such triangles. -/
theorem theorem_3 {C : Type*} (χ : Plane → C) {s g : ℕ} (hg : 2 ≤ g)
    (hex : ∀ Q : Finset Plane, GeneralPosition Q → Q.card = g →
      ((monochromatic χ 3 s (by norm_num)).family Q).Nonempty)
    {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      ((monochromatic χ 3 s (by norm_num)).family P).card := by
  have h := theorem_9 (g := g) (h := 1) (monochromatic χ 3 s (by norm_num))
    ⟨hg, le_rfl, fun Q hQ hcard => Finset.card_pos.2 (hex Q hQ hcard)⟩ hP
  rw [Nat.cast_one, one_mul] at h
  exact h

theorem mem_monochromatic {C : Type*} (χ : Plane → C) {k s : ℕ} {hk : 2 ≤ k}
    {Q T : Finset Plane} (hT : T ⊆ Q) (h1 : T.card = k) (h2 : ∀ x ∈ T, ∀ y ∈ T, χ x = χ y)
    (h3 : ∀ p ∈ Q, p ∈ convexHull ℝ (T : Set Plane) → p ∈ T) :
    T ∈ (monochromatic χ k s hk).family Q := by
  classical
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT, h1, h2, ?_⟩
  refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)).le.trans (Nat.zero_le s)
  rintro p hp ⟨h4, h5⟩
  exact h5 (h3 p hp h4)

/-- Among ten points with two colours there is a monochromatic triangle without interior points,
because three vertices of a 5-hole have the same colour. -/
theorem exists_monochromatic (χ : Plane → Bool) {Q : Finset Plane} (hQ : GeneralPosition Q)
    (h10 : Q.card = 10) : ((monochromatic χ 3 0 (by norm_num)).family Q).Nonempty := by
  classical
  obtain ⟨H, hHQ, hcard, hconv, hempty⟩ := harborth hQ h10
  obtain ⟨c, hc⟩ : ∃ c : Bool, 3 ≤ (H.filter fun x => χ x = c).card := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon true
    have h2 := hcon false
    have h3 := Finset.card_filter_add_card_filter_not (s := H) fun x => χ x = true
    simp only [Bool.not_eq_true] at h3
    omega
  obtain ⟨T, hT, hT3⟩ := Finset.exists_subset_card_eq hc
  have hTH : T ⊆ H := hT.trans (Finset.filter_subset _ _)
  refine ⟨T, mem_monochromatic χ (hTH.trans hHQ) hT3 (fun x hx y hy =>
    (Finset.mem_filter.1 (hT hx)).2.trans (Finset.mem_filter.1 (hT hy)).2.symm) fun p hp hpT => ?_⟩
  by_contra hpn
  have hpH : p ∈ H := hempty p hp (convexHull_mono (Finset.coe_subset.2 hTH) hpT)
  have key : ConvexIndependent ℝ ((↑) : ↥(H : Set Plane) → Plane) := hconv
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff] at key
  have hsub : (T : Set Plane) ⊆ (H : Set Plane) \ {p} := fun x hx =>
    ⟨hTH hx, fun h => hpn (Set.mem_singleton_iff.1 h ▸ hx)⟩
  exact key p hpH (convexHull_mono hsub hpT)

/-- **Theorem 3 for two colours**, with `g = 10`. It does not depend on any assumption. -/
theorem theorem_3_two_colours (χ : Plane → Bool) {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      ((monochromatic χ 3 0 (by norm_num)).family P).card :=
  theorem_3 χ (by norm_num) (fun _ hQ h => exists_monochromatic χ hQ h) hP

end Spread
