import Lax219221.HoleNumbers

/-!
---
title: Removing points on the convex hull creates no holes
type: lemma
---
If a vertex of the convex hull of a point set is removed, no new hole arises. Therefore every set
of $m$ points in general position contains, for every $n\le m$, a set of $n$ points which has at most
as many $k$-holes, for all $k$ at the same time. In particular $h_k(n)\le h_k(n+1)$.
-/

namespace Lax219221.RemovingPoints

open Lax219221.PointSets Lax219221.HoleNumbers

/-- Every set of `n + d` points in general position has a subset of `n` points with at most as
many `k`-holes, for every `k`. -/
axiom exists_subset (d : ℕ) {P : Finset Plane} (hP : GeneralPosition P) {n : ℕ}
    (h : P.card = n + d) :
    ∃ Q ⊆ P, GeneralPosition Q ∧ Q.card = n ∧ ∀ k, numHoles k Q ≤ numHoles k P

/-- The functions `h_k` are monotone. -/
axiom h_le_h_succ (k n : ℕ) : h k n ≤ h k (n + 1)

end Lax219221.RemovingPoints
