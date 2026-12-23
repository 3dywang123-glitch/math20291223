import Lax219221.HoleNumbers

/-!
---
title: Upper bounds for the minimum number of k-holes
type: theorem
---
For all sufficiently large $n$,
$$h_3(n)\le1.6015\,n^2,\qquad h_4(n)\le1.8923\,n^2,\qquad h_5(n)\le0.9801\,n^2,\qquad h_6(n)\le0.1894\,n^2.$$
The best bounds known before are due to Bárány and Valtr, with the constants $1.6196$, $1.9397$, $1.0207$
and $0.2006$.
-/

namespace Lax219221.HoleNumberBounds

open Lax219221.HoleNumbers

/-- The upper bounds for `h_3(n)`, `h_4(n)`, `h_5(n)` and `h_6(n)`. -/
axiom h_le : ∃ N : ℕ, ∀ n ≥ N,
  (h 3 n : ℝ) ≤ 1.6015 * (n : ℝ) ^ 2 ∧ (h 4 n : ℝ) ≤ 1.8923 * (n : ℝ) ^ 2 ∧
    (h 5 n : ℝ) ≤ 0.9801 * (n : ℝ) ^ 2 ∧ (h 6 n : ℝ) ≤ 0.1894 * (n : ℝ) ^ 2

end Lax219221.HoleNumberBounds
