import Lax219221.Constants
import Lax219221.PointSets

/-!
---
title: Point sets with few holes
type: theorem
---
For every $\varepsilon>0$ and all sufficiently large $n$ there is a set $P$ of $n$ points in general position
such that
$$X_k(P)\le(c_k+\varepsilon)\,n^2\quad\text{for }k=3,4,5,6\qquad\text{and}\qquad X_k(P)=0\quad\text{for all }k\ge7.$$
In particular, for all sufficiently large $n$ there is a set of $n$ points in general position which has at most
$1.6015\,n^2$ $3$-holes, at most $1.8923\,n^2$ $4$-holes, at most $0.9801\,n^2$ $5$-holes, at most
$0.1894\,n^2$ $6$-holes and no $k$-holes with $k\ge7$.
-/

namespace Lax219221.FewHoles

open Lax219221.PointSets Lax219221.Constants

/-- Sets with at most `(c_k + ε) n²` `k`-holes, for `k = 3, 4, 5, 6` at the same time, and without
larger holes. -/
axiom exists_points {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
  GeneralPosition P ∧ P.card = n ∧
    (∀ k, 3 ≤ k → k ≤ 6 → (numHoles k P : ℝ) ≤ (c k + ε) * (n : ℝ) ^ 2) ∧
    ∀ k, 7 ≤ k → numHoles k P = 0

/-- The same with rounded constants. -/
axiom exists_points_decimal : ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset Plane,
  GeneralPosition P ∧ P.card = n ∧
    (numHoles 3 P : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧
    (numHoles 4 P : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
    (numHoles 5 P : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧
    (numHoles 6 P : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2 ∧
    ∀ k, 7 ≤ k → numHoles k P = 0

end Lax219221.FewHoles
