import Lax363997.HereditaryPatterns

/-!
# Elementary facts on point sets, their diameter and their smallest distance
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.HereditaryPatterns

lemma dist_le_diam {Q : Finset Plane} {p q : Plane} (hp : p ∈ Q) (hq : q ∈ Q) :
    dist p q ≤ diam Q :=
  Metric.dist_le_diam_of_mem Q.finite_toSet.isBounded hp hq

lemma diam_nonneg (Q : Finset Plane) : 0 ≤ diam Q := Metric.diam_nonneg

lemma diam_pos {Q : Finset Plane} (hQ : 2 ≤ Q.card) : 0 < diam Q := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hQ
  exact (dist_pos.2 hpq).trans_le (dist_le_diam hp hq)

/-- Every nonempty finite set contains two points whose distance is the diameter. -/
lemma exists_dist_eq_diam {L : Finset Plane} (hL : L.Nonempty) :
    ∃ p ∈ L, ∃ q ∈ L, dist p q = diam L := by
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ :=
    (L ×ˢ L).exists_max_image (fun x => dist x.1 x.2) (hL.product hL)
  rw [Finset.mem_product] at hpq
  refine ⟨p, hpq.1, q, hpq.2, le_antisymm (dist_le_diam hpq.1 hpq.2) ?_⟩
  exact Metric.diam_le_of_forall_dist_le dist_nonneg
    fun x hx y hy => hmax (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)

lemma minDist_pos {P : Finset Plane} (hP : 2 ≤ P.card) : 0 < minDist P := by
  unfold minDist
  rw [Finset.infsep_pos_iff_nontrivial, Finset.nontrivial_coe]
  exact Finset.one_lt_card_iff_nontrivial.1 hP

lemma minDist_le_dist {P : Finset Plane} {p q : Plane} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    minDist P ≤ dist p q :=
  Set.infsep_le_dist_of_mem (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq

lemma generalPosition_subset {P Q : Finset Plane} (hP : GeneralPosition P) (hQ : Q ⊆ P) :
    GeneralPosition Q :=
  fun a ha b hb c hc => hP a (hQ ha) b (hQ hb) c (hQ hc)

/-- The properties of a hereditary pattern of type `(g, h)` that are used for the set `P`.
General position is not needed here. -/
structure HereditaryOn (F : Finset Plane → Finset (Finset Plane)) (P : Finset Plane)
    (g h : ℕ) : Prop where
  subset_of_mem : ∀ Q ⊆ P, ∀ L ∈ F Q, L ⊆ Q
  two_le_card : ∀ Q ⊆ P, ∀ L ∈ F Q, 2 ≤ L.card
  hereditary : ∀ K : Set Plane, Convex ℝ K → ∀ P' : Finset Plane,
    (P' : Set Plane) = (P : Set Plane) ∩ K → F P' ⊆ F P
  type : ∀ Q ⊆ P, Q.card = g → h ≤ (F Q).card

lemma hereditaryOn_of_isOfType {𝓛 : HereditaryPattern} {g h : ℕ}
    (h𝓛 : 𝓛.IsOfType g h) {P : Finset Plane} (hP : GeneralPosition P) :
    HereditaryOn 𝓛.family P g h where
  subset_of_mem Q hQ := 𝓛.subset_of_mem Q (generalPosition_subset hP hQ)
  two_le_card Q hQ := 𝓛.two_le_card Q (generalPosition_subset hP hQ)
  hereditary K hK P' hP' := 𝓛.hereditary P hP K hK P' hP'
  type Q hQ := h𝓛.2.2 Q (generalPosition_subset hP hQ)

end Lax363997Proofs
