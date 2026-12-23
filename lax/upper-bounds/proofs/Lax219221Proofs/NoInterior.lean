import Lax219221.HoleNumbers
import Lax219221.LatticePolygons
import Lax219221.PerturbedGrid
import Lax219221.PointSets
import Lax219221.Position
import Lax219221Proofs.Classify

/-!
# The condition on the interior of the convex hull
-/

namespace Lax219221Proofs

open Lax219221.LatticePolygons Lax219221.Position
open Lax219221.HoleNumbers (h)
open Lax219221.PerturbedGrid (cr)
open Lax219221.PointSets (Plane)
open Finset Filter Topology

variable {S : Finset (ℤ × ℤ)}

theorem cr_lp (A B C : ℤ × ℤ) : cr (lp A) (lp B) (lp C) = ((o A B C : ℤ) : ℝ) := by
  simp only [cr, lp_zero, lp_one, o]; push_cast; ring

/-- The points strictly inside a triangle lie in the interior of the convex hull. -/
theorem mem_interior_tri {s : Set Plane} {A B C Q : Plane} (hA : A ∈ s) (hB : B ∈ s) (hC : C ∈ s)
    (h1 : 0 < cr A B Q) (h2 : 0 < cr B C Q) (h3 : 0 < cr C A Q) :
    Q ∈ interior (convexHull ℝ s) := by
  have hc : ∀ A B : Plane, Continuous fun x : Plane => cr A B x := fun A B => by
    unfold cr; fun_prop
  refine mem_interior.2 ⟨{x | 0 < cr A B x} ∩ ({x | 0 < cr B C x} ∩ {x | 0 < cr C A x}),
    fun x hx => mem_tri hx.1 hx.2.1 hx.2.2 hA hB hC, ?_, h1, h2, h3⟩
  exact (isOpen_lt continuous_const (hc A B)).inter
    ((isOpen_lt continuous_const (hc B C)).inter (isOpen_lt continuous_const (hc C A)))

/-- `cr A B` along a line. -/
theorem cr_add_smul (A B Q v : Plane) (t : ℝ) :
    cr A B (Q + t • v) = cr A B Q + t * ((B 0 - A 0) * v 1 - (B 1 - A 1) * v 0) := by
  simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- If no lattice point lies in the interior of the convex hull of `S`, then `S` is thin. -/
theorem thin_of_interior
    (hS : ∀ q : ℤ × ℤ, lp q ∉ interior (convexHull ℝ (lp '' (S : Set (ℤ × ℤ))))) : Thin S where
  tri A hA B hB C hC q h1 h2 h3 := by
    refine hS q (mem_interior_tri (Set.mem_image_of_mem _ (mem_coe.2 hA))
      (Set.mem_image_of_mem _ (mem_coe.2 hB)) (Set.mem_image_of_mem _ (mem_coe.2 hC)) ?_ ?_ ?_)
    all_goals rw [cr_lp]; exact_mod_cast ‹_›
  side := by
    rintro A hA B hB C hC D hD q ⟨v, w, hd, i, s, hi, his, hq, hB'⟩ h1 h2
    -- `q` lies on the sides of the triangles `A B C` and `B A D`
    have hs : 0 < s := hi.trans his
    have pos : ∀ {x y z : ℤ}, 0 < x → 0 < y → s * z = x * y → 0 < z := fun hx hy h => by
      have : 0 < s * _ := h ▸ mul_pos hx hy
      exact (pos_iff_pos_of_mul_pos this).1 hs
    have o1 : o A B q = 0 := by rw [hq, hB']; simp only [o, co]; ring
    have o2 : 0 < o B C q := pos (show 0 < s - i by omega) h1 (by
      rw [hq, hB']; simp only [o, co]; ring)
    have o3 : 0 < o C A q := pos hi h1 (by rw [hq, hB']; simp only [o, co]; ring)
    have o4 : 0 < o A D q := pos hi h2 (by rw [hq, hB']; simp only [o, co]; ring)
    have o5 : 0 < o D B q := pos (show 0 < s - i by omega) h2 (by
      rw [hq, hB']; simp only [o, co]; ring)
    have cast : ∀ {X Y Z : ℤ × ℤ}, 0 < o X Y Z → 0 < cr (lp X) (lp Y) (lp Z) := fun h => by
      rw [cr_lp]; exact_mod_cast h
    -- the points `q + t (C - D)` and `q - t (C - D)` lie inside the triangles
    have hm : ∀ Z ∈ S, lp Z ∈ lp '' (S : Set (ℤ × ℤ)) := fun Z hZ =>
      Set.mem_image_of_mem _ (mem_coe.2 hZ)
    have hAB : ∀ t : ℝ, cr (lp A) (lp B) (lp q + t • (lp C - lp D)) =
        t * (((o A B C : ℤ) : ℝ) + ((o B A D : ℤ) : ℝ)) := fun t => by
      rw [cr_add_smul, cr_lp, o1]
      simp only [PiLp.sub_apply, lp_zero, lp_one, o]; push_cast; ring
    have hpos : (0 : ℝ) < ((o A B C : ℤ) : ℝ) + ((o B A D : ℤ) : ℝ) := by
      have a : (0 : ℝ) < ((o A B C : ℤ) : ℝ) := by exact_mod_cast h1
      have b : (0 : ℝ) < ((o B A D : ℤ) : ℝ) := by exact_mod_cast h2
      linarith
    have ev : ∀ {X Y : ℤ × ℤ} (v : Plane), 0 < o X Y q →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < cr (lp X) (lp Y) (lp q + t • v) := fun v h => by
      simp only [cr_add_smul]; exact ev_pos (cast h)
    have ev0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, t0, t1, t2, t3, t4⟩ := (ev0.and ((ev (lp C - lp D) o2).and ((ev (lp C - lp D) o3).and
        ((ev (-(lp C - lp D)) o4).and (ev (-(lp C - lp D)) o5))))).exists
    have m1 := mem_interior_tri (hm A hA) (hm B hB) (hm C hC)
      (by rw [hAB]; exact mul_pos t0 hpos) t1 t2
    have m2 := mem_interior_tri (hm B hB) (hm A hA) (hm D hD)
      (by
        rw [cr_swap, smul_neg, ← neg_smul, hAB]
        have := mul_pos t0 hpos
        linarith) t3 t4
    have m3 := (convex_convexHull ℝ (lp '' (S : Set (ℤ × ℤ)))).interior m1 m2
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    refine hS q ?_
    convert m3 using 1
    module

/--
---
conclusion: Lax219221.LatticePolygons.twoLines_or_threeLines
---
An interior point of a triangle with vertices in $S$ lies in the interior of $\operatorname{conv}S$. The same is true for a
point strictly between two points $A,B\in S$ if there are points $C,D\in S$ on different sides of the line $AB$, because this point lies between two points which
are close to it and inside the triangles $ABC$ and $BAD$. So the assumption for triangles and quadrilaterals is satisfied. The case $|S|\le1$ is
trivial.
-/
theorem twoLines_or_threeLines_proof
    (hS : ∀ q : ℤ × ℤ, lp q ∉ interior (convexHull ℝ (lp '' (S : Set (ℤ × ℤ))))) :
    TwoLines S ∨ ThreeLines S := by
  by_cases h2 : 2 ≤ S.card
  · exact classify (thin_of_interior hS) h2
  · left
    rcases S.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
    · exact ⟨(0, 0), (1, 0), (0, 1), by simp [det], by simp⟩
    · refine ⟨A, (1, 0), (0, 1), by simp [det], fun z hz => ⟨0, 0, Or.inl rfl, ?_⟩⟩
      rw [card_le_one.1 (show S.card ≤ 1 by omega) z hz A hA]
      simp [co]

end Lax219221Proofs
