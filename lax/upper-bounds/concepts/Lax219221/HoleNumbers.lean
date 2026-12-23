import Lax219221.PointSets

/-!
---
title: The minimum number of k-holes
type: definition
---
For integers $k\ge3$ and $n\ge0$ let $h_k(n)$ be the smallest number of $k$-holes of a set of $n$
points in general position in the plane, that is,
$$h_k(n)=\min\{X_k(P):\ |P|=n\}.$$
By a construction of Horton $h_k(n)=0$ for $k\ge7$. For $3\le k\le6$ the functions $h_k$ grow at
most quadratically.
-/

namespace Lax219221.HoleNumbers

open Lax219221.PointSets

/-- `h_k(n)`: the smallest number of `k`-holes of a set of `n` points in general position. -/
noncomputable def h (k n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n ∧ numHoles k P = m}

end Lax219221.HoleNumbers
