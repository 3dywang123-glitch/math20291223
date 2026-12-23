import Lax219221.Averages
import Mathlib.Data.Nat.Log

/-!
---
title: The averages for odd t, types F' and H
type: proposition
---
Let $t\ge3$ be odd and $w=\lfloor\log_2t\rfloor$. Then
$$E_t^{F'}=E_t^H=\bigl(1+(2-2^{1-w})q+(1-2^{1-w})q^2\bigr)^2.$$
-/

namespace Lax219221.OddSpans

open Lax219221.Signatures Lax219221.Averages Polynomial

/-- The average for odd `t ≥ 3` and the types `F'` and `H`. -/
axiom hasAvg_odd {K : Kind} (hK : K ≠ .F) {t : ℕ} (ht : t % 2 = 1) (h3 : 3 ≤ t) :
    HasAvg K t ((1 + C (2 - 2 * (1 / 2) ^ Nat.log 2 t) * X +
      C (1 - 2 * (1 / 2) ^ Nat.log 2 t) * X ^ 2) ^ 2)

end Lax219221.OddSpans
