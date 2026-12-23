import Lax219221.Position
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Int.Interval

/-!
---
title: Holes of the points on one lattice line
type: lemma
---
Let $f$ be a function on $\{0,1,\dots,t\}$, $t\ge1$, for which the positions of any three points on
the graph are those of one of the functions $F_\tau$, $F'_\tau$, $H_\tau$. An *upper chain* over $0t$
is a sequence $0=k_0<k_1<\dots<k_{j+1}=t$ such that $k_1,\dots,k_j$ lie above $0t$ and every
integer above $0t$ lies above every pair of elements of the chain which encloses it. *Lower chains* are
defined symmetrically. Let $U_t(q)$ and $L_t(q)$ be the sums of $q^j$ over all upper and all lower chains,
respectively.

The upper and the lower boundary of a hole can be chosen independently. Hence for $k\ge0$ the number of
$(k+2)$-holes of the points $(i,f(i))$, $0\le i\le t$, which contain the first point and the last point
is the coefficient of $q^k$ in the polynomial $U_t(q)L_t(q)$.

The formal definition of a hole says that no point of the graph lies in the convex hull of the other
points of $H$. For the points of $H$ this is convex position, and for the other points it is emptiness.
-/

namespace Lax219221.OneLineHoles

open Lax219221.Signatures Lax219221.Position Finset Polynomial

/-- The point of the graph of `f` over `i`. -/
def pt (f : ℤ → ℝ) (i : ℤ) : ℝ × ℝ := ((i : ℝ), f i)

/-- `H` is a hole of the set of the points `(i, f i)`, `0 ≤ i ≤ t`: no point of the set lies in the
convex hull of the other points of `H`. -/
def IsHole (f : ℤ → ℝ) (t : ℤ) (H : Finset ℤ) : Prop :=
  H ⊆ Icc 0 t ∧ ∀ k ∈ Icc 0 t, pt f k ∉ convexHull ℝ (pt f '' ((H.erase k : Finset ℤ) : Set ℤ))

open Classical in
/-- The holes which contain the first and the last point. -/
noncomputable def holes (f : ℤ → ℝ) (t : ℤ) : Finset (Finset ℤ) :=
  (Icc 0 t).powerset.filter fun H => 0 ∈ H ∧ t ∈ H ∧ IsHole f t H

/-- The positions of any three points of the graph of `f` over `0, …, t` are those of the function of
type `K` which belongs to the signature `τ`. -/
def Agree (K : Kind) (τ : Signature) (f : ℤ → ℝ) (t : ℤ) : Prop :=
  ∀ i k j, 0 ≤ i → i < k → k < j → j ≤ t →
    (RAbove f i k j ↔ Above K τ i k j) ∧ (RBelow f i k j ↔ Below K τ i k j)

/-- An upper chain over `0 t`, given by the set `S` of its interior vertices: they lie above
`0 t`, and every number above `0 t` lies above every pair of elements of `S ∪ {0, t}` which
encloses it. -/
def UpperChain (K : Kind) (τ : Signature) (t : ℤ) (S : Finset ℤ) : Prop :=
  (∀ k ∈ S, 0 < k ∧ k < t ∧ Above K τ 0 k t) ∧
  ∀ k, 0 < k → k < t → Above K τ 0 k t →
    ∀ p ∈ insert 0 (insert t S), ∀ q ∈ insert 0 (insert t S), p < k → k < q → Above K τ p k q

open Classical in
/-- The family of all upper chains. -/
noncomputable def upChains (K : Kind) (τ : Signature) (t : ℤ) : Finset (Finset ℤ) :=
  (Ioo 0 t).powerset.filter (UpperChain K τ t)

/-- `U_t(q)`: the sum of `q^j` over all upper chains, `j` being the number of interior
vertices. -/
noncomputable def U (K : Kind) (τ : Signature) (t : ℤ) : ℚ[X] := ∑ S ∈ upChains K τ t, X ^ S.card

/-- `L_t(q)`: the same for lower chains. These are the upper chains of the function `-f`, which
belongs to the signature `-τ`. -/
noncomputable def L (K : Kind) (τ : Signature) (t : ℤ) : ℚ[X] := U K τ.neg t

/-- The number of the holes with `k + 2` points which contain the first and the last point. -/
axiom card_holes {K : Kind} {τ : Signature} {f : ℤ → ℝ} {t : ℤ} (hf : Agree K τ f t) (ht : 0 < t)
    (k : ℕ) :
    (((holes f t).filter fun H => H.card = k + 2).card : ℚ) = (U K τ t * L K τ t).coeff k

end Lax219221.OneLineHoles
