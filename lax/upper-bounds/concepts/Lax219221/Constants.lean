import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
---
title: The four constants
type: proposition
---
Let $p=3/\pi^2$,
$$\beta=\sum_{\substack{z\ge3\\z\text{ odd}}}\frac1{z^2\,2^{\lfloor\log_2z\rfloor}}=0.0758287\dots,\qquad
\gamma=\sum_{\substack{z\ge3\\z\text{ odd}}}\frac1{z^2\,4^{\lfloor\log_2z\rfloor}}=0.0321068\dots$$
and
$$c_3=\frac53+\frac{2+\sqrt3}{27}-p\Bigl(\frac{259}{648}+\frac{32}9\beta\Bigr),\qquad c_4=2c_3+c_6-\frac32,$$
$$c_6=\frac14+\frac{2+\sqrt3}{54}-p\Bigl(\frac{260869}{793800}+\frac{32}9\beta-\frac{16}3\gamma\Bigr),\qquad c_5=c_3+2c_6-1.$$
Then $c_3=1.601446\dots$, $c_4=1.892209\dots$, $c_5=0.980079\dots$ and $c_6=0.189316\dots$. In particular,
$c_3<1.6015$, $c_4<1.8923$, $c_5<0.9801$ and $c_6<0.1894$.

The formal statement consists of these four inequalities.
-/

namespace Lax219221.Constants

open Real

/-- `p = 3 / π²`. -/
noncomputable def p : ℝ := 3 / π ^ 2

/-- The sum `β` of `2^(-⌊log₂ z⌋) / z²` over the odd numbers `z = 2 k + 3 ≥ 3`. -/
noncomputable def beta : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ Nat.log 2 (2 * k + 3) / ((2 * k + 3 : ℕ) : ℝ) ^ 2

/-- The sum `γ` of `4^(-⌊log₂ z⌋) / z²` over the odd numbers `z = 2 k + 3 ≥ 3`. -/
noncomputable def gamma : ℝ :=
  ∑' k : ℕ, (1 / 4 : ℝ) ^ Nat.log 2 (2 * k + 3) / ((2 * k + 3 : ℕ) : ℝ) ^ 2

/-- The constant `c_3`. -/
noncomputable def c3 : ℝ := 5 / 3 + (2 + √3) / 27 - p * (259 / 648 + 32 / 9 * beta)

/-- The constant `c_6`. -/
noncomputable def c6 : ℝ :=
  1 / 4 + (2 + √3) / 54 - p * (260869 / 793800 + 32 / 9 * beta - 16 / 3 * gamma)

/-- The constant `c_4`. -/
noncomputable def c4 : ℝ := 2 * c3 + c6 - 3 / 2

/-- The constant `c_5`. -/
noncomputable def c5 : ℝ := c3 + 2 * c6 - 1

/-- The constants `c_k` for `k = 3, 4, 5, 6`. -/
noncomputable def c : ℕ → ℝ
  | 3 => c3
  | 4 => c4
  | 5 => c5
  | 6 => c6
  | _ => 0

/-- The numerical bounds. -/
axiom constants_lt : c3 < 1.6015 ∧ c4 < 1.8923 ∧ c5 < 0.9801 ∧ c6 < 0.1894

end Lax219221.Constants
