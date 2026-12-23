import Lax363997.PointSets

/-!
---
title: Cutting a point set into narrow strips
type: lemma
---
Let $g\ge2$ be an integer, let $P$ be a set of $n$ points and let $Z\subseteq P$ be a set of $z$ points.
Let $u$ be a unit vector such that the numbers $\langle p,u\rangle$, $p\in P$, are pairwise distinct. Then there
are $s\ge\lfloor n/g\rfloor-z$ pairwise disjoint closed strips orthogonal to $u$, each of which contains
exactly $g$ points of $P$ and no point of $Z$, and the sum of whose widths is at most the
diameter of $P\setminus Z$.
-/

namespace Lax363997.Strips

open Lax363997.PointSets

/-- The closed strip of all points `x` with `a ≤ ⟨x, u⟩ ≤ b`. If `u` is a unit vector and `a ≤ b`,
then `b - a` is its width. -/
def strip (u : Plane) (a b : ℝ) : Set Plane :=
  {x | a ≤ inner ℝ x u ∧ inner ℝ x u ≤ b}

open Classical in
/-- There are `s ≥ ⌊n / g⌋ - |Z|` disjoint strips orthogonal to `u` which contain exactly `g` points of
`P` and no point of `Z`, and the sum of their widths is at most the diameter of `P \ Z`. -/
axiom exists_strips {P Z : Finset Plane} (hZP : Z ⊆ P) {g : ℕ} (hg : 2 ≤ g) {u : Plane}
    (hu : ‖u‖ = 1) (hinj : Set.InjOn (fun p : Plane => inner ℝ p u) P) :
    ∃ (s : ℕ) (a b : Fin s → ℝ),
      P.card / g ≤ s + Z.card ∧
      (∀ i, a i ≤ b i) ∧
      (∀ i j, i ≠ j → Disjoint (strip u (a i) (b i)) (strip u (a j) (b j))) ∧
      (∀ i, (P.filter (· ∈ strip u (a i) (b i))).card = g) ∧
      (∀ i, ∀ z ∈ Z, z ∉ strip u (a i) (b i)) ∧
      ∑ i, (b i - a i) ≤ diam (P \ Z)

end Lax363997.Strips
