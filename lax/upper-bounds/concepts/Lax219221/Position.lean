import Lax219221.Signatures

/-!
---
title: Positions of three points on the graph
type: lemma
---
Let $f$ be one of the functions $F_\tau$, $F'_\tau$, $H_\tau$. For integers $i<k<j$ we say that $k$
lies *above* (*below*) the pair $ij$ if the point $(k,f(k))$ lies above (below) the segment from
$(i,f(i))$ to $(j,f(j))$ for all sufficiently small $\delta>0$. The number
$f(k)(j-i)-f(i)(j-k)-f(j)(k-i)$ is a power series in $\delta$ with integral coefficients, so $k$ lies
above $ij$ if and only if the first non-zero coefficient of this series is positive. This is the
definition which is used in the formal text; it is equivalent to the condition on the real
functions for every $\delta$ with $0<\delta\le1/(12(j-i)+2)$.

Let $g$ be the leading term of $f$, that is, $g=2\tau_0+\tau_1$ if $f=F_\tau$ and $g=\tau_0$
otherwise. If $i,k,j$ are not all congruent modulo $4$ (for $f=F_\tau$) or modulo $2$ (otherwise), then
the points $(i,g(i))$, $(k,g(k))$, $(j,g(j))$ are not collinear. Hence $k$ lies above $ij$ if and only if this
is true for the leading terms. By passing to residue classes it follows that the points $(i,f(i))$ are
in general position: $k$ always lies either above or below the pair $ij$.
-/

namespace Lax219221.Position

open Lax219221.Signatures

/-- `(j - i)` times the height of the point `(k, u k)` over the line through `(i, u i)` and
`(j, u j)`. -/
def D (u : ℤ → ℤ) (i k j : ℤ) : ℤ := u k * (j - i) - u i * (j - k) - u j * (k - i)

/-- The first non-zero term of the sequence is positive. -/
def LexPos (d : ℕ → ℤ) : Prop := ∃ n, (∀ m < n, d m = 0) ∧ 0 < d n

/-- `k` lies above the pair `i j`, for small `δ`. -/
def Above (K : Kind) (τ : Signature) (i k j : ℤ) : Prop :=
  LexPos fun n => D (coeff τ K n) i k j

/-- `k` lies below the pair `i j`, for small `δ`. -/
def Below (K : Kind) (τ : Signature) (i k j : ℤ) : Prop :=
  LexPos fun n => -D (coeff τ K n) i k j

/-- For `i < k < j`: the point `(k, f k)` lies above the line through `(i, f i)` and `(j, f j)`. -/
def RAbove (f : ℤ → ℝ) (i k j : ℤ) : Prop :=
  f i * ((j : ℝ) - k) + f j * ((k : ℝ) - i) < f k * ((j : ℝ) - i)

/-- For `i < k < j`: the point `(k, f k)` lies below the line through `(i, f i)` and `(j, f j)`. -/
def RBelow (f : ℤ → ℝ) (i k j : ℤ) : Prop :=
  f k * ((j : ℝ) - i) < f i * ((j : ℝ) - k) + f j * ((k : ℝ) - i)

/-- The leading term has the period `4` for the type `F` and the period `2` for the other types. -/
def modulus : Kind → ℤ
  | .F => 4
  | .G => 2
  | .H => 2

/-- If `i, k, j` are not all congruent modulo `4` (type `F`) or `2` (types `F'`, `H`), then the
points on the graph of the leading term are not collinear. -/
axiom leading_ne_zero (K : Kind) (τ : Signature) {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬(modulus K ∣ k - i ∧ modulus K ∣ j - k)) : D (coeff τ K 0) i k j ≠ 0

/-- In this case the position of `k` with respect to `i j` is that of the leading term. -/
axiom above_iff_leading (K : Kind) (τ : Signature) {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h : ¬(modulus K ∣ k - i ∧ modulus K ∣ j - k)) :
    Above K τ i k j ↔ 0 < D (coeff τ K 0) i k j

/-- The points of the graph are in general position. -/
axiom above_or_below (K : Kind) (τ : Signature) {i k j : ℤ} (h1 : i < k) (h2 : k < j) :
    Above K τ i k j ∨ Below K τ i k j

/-- "Above" and "below" describe the positions of the points on the graph of the real function,
for all sufficiently small `δ > 0`. -/
axiom rAbove_iff {K : Kind} {τ : Signature} {δ : ℝ} {i k j : ℤ} (h1 : i < k) (h2 : k < j)
    (h0 : 0 < δ) (hδ : δ * (12 * ((j : ℝ) - i) + 2) ≤ 1) :
    (RAbove (fn K τ δ) i k j ↔ Above K τ i k j) ∧ (RBelow (fn K τ δ) i k j ↔ Below K τ i k j)

end Lax219221.Position
