import Lax219221.Averages

/-!
---
title: The averages for even t which are not powers of two
type: proposition
---
Let $t$ be even and not a power of $2$. Then $E_t^H=E_{t/2}^H$, $E_t^{F'}=E_{t/2}^F$, and
$E_t^F=E_{t/2}^{F'}$ if $t\ne6$. Moreover, $E_6^F=(1+q)^2(1+\frac12q)$.

In the formal text $t$ is replaced by $2t$.
-/

namespace Lax219221.EvenSpans

open Lax219221.Signatures Lax219221.Averages Polynomial

/-- `E_{2t}` is the average `E_t` for the type of the restriction to the even numbers. The only
exception is `2 t = 6` for the type `F`. -/
axiom hasAvg_even {K : Kind} {t : ℕ} (ht : 0 < t) (hp : ∀ e : ℕ, t ≠ 2 ^ e)
    (h3 : K = .F → t ≠ 3) {E : ℚ[X]} (h : HasAvg K.next t E) : HasAvg K (2 * t : ℕ) E

/-- The average for `t = 6` and the type `F`. -/
axiom hasAvg_six : HasAvg .F 6 ((1 + X) ^ 2 * (1 + C (1 / 2) * X))

end Lax219221.EvenSpans
