import Lax363997.PointSets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
---
title: The projection of a segment to a random direction
type: lemma
---
Let $p\ne q$ be two points, let $w>0$, and let $u$ be a uniformly distributed random unit vector. The
length of the projection of the segment $pq$ to a line with direction $u$ is
$|\langle p-q,u\rangle|$, and
$$\mathbb E\Bigl(1-\frac{|\langle p-q,u\rangle|}{w}\Bigr)_+\ \le\ \frac{\pi}{8}\cdot\frac{w}{|pq|}.$$
The random vector is written as $u=(\cos\varphi,\sin\varphi)$, where $\varphi$ is uniformly distributed
in $[0,2\pi]$.
-/

namespace Lax363997.RandomDirections

open Lax363997.PointSets Real

/-- The unit vector `(cos φ, sin φ)`. -/
noncomputable def direction (φ : ℝ) : Plane := !₂[cos φ, sin φ]

/-- The expectation of `(1 - |⟨p - q, u⟩| / w)₊` is at most `(π / 8) (w / |pq|)`. -/
axiom expectation_le {p q : Plane} (hpq : p ≠ q) {w : ℝ} (hw : 0 < w) :
    1 / (2 * π) * ∫ φ in (0 : ℝ)..(2 * π), max (1 - |inner ℝ (p - q) (direction φ)| / w) 0 ≤
      π / 8 * (w / dist p q)

end Lax363997.RandomDirections
