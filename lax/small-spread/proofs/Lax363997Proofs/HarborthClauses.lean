import Lax363997Proofs.Resolution
import Lax363997Proofs.HarborthData

/-!
# The clauses for Harborth's theorem

The variables stand for statements about ten points `q 0, …, q 9`, see `Harborth.lean`. The kernel
of Lean checks that the clauses contradict each other.
-/

namespace Lax363997Proofs.Harborth

/-- The number of the triple `a < b < c`. -/
def tri (a b c : ℕ) : ℕ := a + b * (b - 1) / 2 + c * (c - 1) * (c - 2) / 6

/-- The literal "`x`, `y`, `z` are oriented counterclockwise". -/
def sorted (x y z : ℕ) : ℕ × Bool :=
  if x < y then if y < z then (tri x y z, true) else if x < z then (tri x z y, false)
      else (tri z x y, true)
  else if x < z then (tri y x z, false) else if y < z then (tri y z x, true)
      else (tri z y x, false)

/-- The variable "`p` lies in the triangle `a`, `b`, `c`", where `a < b < c` and `a < p < c`. -/
def inside (p a b c : ℕ) : ℕ :=
  if p < b then 240 + 2 * (10 * tri a p b + c) else 240 + 2 * (10 * tri a b p + c) + 1

/-- For `a < b < c < d` the orientations of `abc`, `abd`, `acd`, `bcd` change at most once. The
triple with the number `i` is left out. -/
def sig (b : Bool) (i a₁ a₂ a₃ a₄ : ℕ) : List (ℕ × Bool) :=
  match i with
  | 0 => [(tri a₁ a₂ a₄, b), (tri a₁ a₃ a₄, !b), (tri a₂ a₃ a₄, b)]
  | 1 => [(tri a₁ a₂ a₃, b), (tri a₁ a₃ a₄, !b), (tri a₂ a₃ a₄, b)]
  | 2 => [(tri a₁ a₂ a₃, b), (tri a₁ a₂ a₄, !b), (tri a₂ a₃ a₄, b)]
  | _ => [(tri a₁ a₂ a₃, b), (tri a₁ a₂ a₄, !b), (tri a₁ a₃ a₄, b)]

/-- The opposite literal. -/
def neg (x : ℕ × Bool) : ℕ × Bool := (x.1, !x.2)

/-- The clause with a given number. The last six digits are the indices of points and, in some
cases, the number of a clause in a group of similar clauses. -/
def lits (code : ℕ) : List (ℕ × Bool) :=
  let e := code % 10
  let d := code / 10 % 10
  let c := code / 100 % 10
  let b := code / 1000 % 10
  let a := code / 10000 % 10
  let s := code / 100000 % 10
  match code / 1000000 with
  | 1 => if 0 < b ∧ b < c ∧ c < d ∧ d < e then sig (s == 0) a b c d e else []
  | 2 => if c < d ∧ d < e then (120 + tri c d e, true) ::
      ((List.range 10).filter fun x => c < x ∧ x < e ∧ x ≠ d).map fun x => (inside x c d e, true)
      else []
  | 3 => if b < c ∧ c < d ∧ b < e ∧ e < d ∧ e ≠ c then
      (inside e b c d, false) ::
        match a with
        | 0 => [(tri b c d, false), (tri b e d, true)]
        | 1 => [(tri b c d, true), (tri b e d, false)]
        | 2 => [(tri b c d, false), (if e < c then tri b e c else tri c e d, false)]
        | _ => [(tri b c d, true), (if e < c then tri b e c else tri c e d, true)]
      else []
  | 4 => if [a, b, c, d, e].Nodup then
      [neg (sorted a b c), neg (sorted a b d), neg (sorted a b e), neg (sorted a c d),
        neg (sorted a c e), neg (sorted a d e), neg (sorted b c d), neg (sorted b c e),
        neg (sorted b d e), neg (sorted c d e), (120 + (sorted a b c).1, false),
        (120 + (sorted a c d).1, false), (120 + (sorted a d e).1, false)]
      else []
  | 5 => if 0 < d ∧ d < e then [(tri 0 d e, true)] else []
  | _ => []

set_option maxRecDepth 100000 in
/-- The kernel checks the resolution proof. -/
theorem run_eq : Resolution.run lits clauses steps = true := by decide +kernel

end Lax363997Proofs.Harborth
