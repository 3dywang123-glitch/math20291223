import Lax219221.Averages
import Mathlib.Data.Nat.Log

/-!
---
title: The averages for odd t, type F
type: proposition
---
Let $t\ge7$ be odd and $w=\lfloor\log_2t\rfloor$. Then
$$E_t^F=\tfrac14\bigl(1+(2-2^{2-w})q+(1-2^{2-w})q^2\bigr)^2+\tfrac12(1+q)^3+\tfrac14(1+q)^{\eta(t)},$$
where $\eta(t)=4$ if $t\equiv\pm1\pmod{12}$ and $\eta(t)=2$ otherwise. Moreover, $E_3^F=(1+q)^2$ and
$E_5^F=\frac34(1+q)^2+\frac14(1+q)^4$.
-/

namespace Lax219221.OddSpansMerged

open Lax219221.Signatures Lax219221.Averages Polynomial

/-- The average for odd `t ≥ 7` and the type `F`. -/
axiom hasAvg_odd {t : ℕ} (ht : t % 2 = 1) (h7 : 7 ≤ t) :
    HasAvg .F t (C (1 / 4) * (1 + C (2 - 4 * (1 / 2) ^ Nat.log 2 t) * X +
        C (1 - 4 * (1 / 2) ^ Nat.log 2 t) * X ^ 2) ^ 2 +
      C (1 / 2) * (1 + X) ^ 3 +
      C (1 / 4) * (1 + X) ^ (if t % 12 = 1 ∨ t % 12 = 11 then 4 else 2))

/-- The average for `t = 3` and the type `F`. -/
axiom hasAvg_three : HasAvg .F 3 ((1 + X) ^ 2)

/-- The average for `t = 5` and the type `F`. -/
axiom hasAvg_five : HasAvg .F 5 (C (3 / 4) * (1 + X) ^ 2 + C (1 / 4) * (1 + X) ^ 4)

end Lax219221.OddSpansMerged
