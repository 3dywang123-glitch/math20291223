import Lax219221.OneLineHoles

/-!
---
title: The average number of holes on a lattice line
type: definition
---
Let $K$ be one of the types $F$, $F'$, $H$ and let $t\ge1$. The polynomial $E^K_t(q)$ is the average of
$U_t(q)L_t(q)$ over the functions of type $K$ which belong to the signatures $\tau^{x,a}$, where $\tau$ is a fixed
signature, $x$ runs through all residues and $a$ through all odd residues modulo a sufficiently large power
of $2$. It does not depend on $\tau$. The coefficient of $q^{k-2}$ in $E^K_t$ is the average number of
$k$-holes with prescribed first and last vertices $P$ and $P+tv$ on a lattice line with the direction $v=(a,b)$.

In the formal text $a=2n+1$, and `HasAvg K t E` says that $E$ is this average for every signature $\tau$. The
average over the vectors $v$ with $v_2(a)=\rho$ is obtained by replacing $\tau$ by its restriction to a
residue class modulo $2^\rho$.
-/

namespace Lax219221.Averages

open Lax219221.Signatures Lax219221.OneLineHoles Finset Polynomial

/-- `f` has the average `m` over all `x < 2^R` and `n < 2^S`, for all large `R`, `S`. -/
def Mean₂ (f : ℕ → ℕ → ℚ[X]) (m : ℚ[X]) : Prop :=
  ∃ R₀, ∀ R ≥ R₀, ∀ S ≥ R₀,
    ∑ x ∈ range (2 ^ R), ∑ n ∈ range (2 ^ S), f x n = C (2 ^ R * 2 ^ S : ℚ) * m

/-- `E` is the average of `U_t L_t`, for functions of type `K`, over the signatures `τ^{x,a}`
with odd `a = 2 n + 1`, for every signature `τ`. -/
def HasAvg (K : Kind) (t : ℤ) (E : ℚ[X]) : Prop :=
  ∀ τ : Signature, Mean₂ (fun x n => U K (τ.restrict x 0 n) t * L K (τ.restrict x 0 n) t) E

end Lax219221.Averages
