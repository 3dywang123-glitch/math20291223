import Lax363997.Strips
import Lax363997Proofs.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Cutting a point set into narrow strips

A direction is given by a linear function `f : Plane → ℝ` with `|f x - f y| ≤ |xy|`
which takes different values at the points of `P`. The points of `P` are ordered by the value
of `f` and divided into blocks of `g` consecutive points. The blocks lie in disjoint strips.
-/

namespace Lax363997Proofs

open Lax363997.PointSets Lax363997.Strips

open Classical in
/-- The points of `P`, listed by increasing value of `f`. -/
lemma exists_enum (P : Finset Plane) (f : Plane → ℝ) (hf : Set.InjOn f P) :
    ∃ T : ℕ → Plane, (∀ j < P.card, T j ∈ P) ∧ (∀ p ∈ P, ∃ j < P.card, T j = p) ∧
      ∀ i j, i < j → j < P.card → f (T i) < f (T j) := by
  have hcard : (P.image f).card = P.card := Finset.card_image_of_injOn hf
  have ht : ∀ j : Fin P.card, ∃ p ∈ P, f p = (P.image f).orderEmbOfFin hcard j := fun j =>
    Finset.mem_image.1 ((P.image f).orderEmbOfFin_mem hcard j)
  choose S hSP hSt using ht
  refine ⟨fun j => if h : j < P.card then S ⟨j, h⟩ else 0, ?_, ?_, ?_⟩
  · intro j hj
    simp only [hj, ↓reduceDIte]
    exact hSP _
  · intro p hp
    have h1 : f p ∈ Set.range ((P.image f).orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem f hp)
    obtain ⟨j, hj⟩ := h1
    refine ⟨j, j.2, ?_⟩
    simp only [j.2, ↓reduceDIte, Fin.eta]
    exact hf (hSP j) hp ((hSt j).trans hj)
  · intro i j hij hj
    simp only [hj, hij.trans hj, ↓reduceDIte]
    rw [hSt, hSt]
    exact ((P.image f).orderEmbOfFin hcard).strictMono (by exact hij)

/-- The sum of the lengths of consecutive intervals `[a i, b i]`, `i ∈ I`,
is at most the length of an interval which contains them. -/
lemma sum_widths_le {a b : ℕ → ℝ} {I : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hdiam : ∀ i ∈ I, ∀ j ∈ I, b j - a i ≤ D) :
    ∑ i ∈ I, (b i - a i) ≤ D := by
  have key : I = ∅ ∨ ∃ i ∈ I, ∃ j ∈ I, (∀ k ∈ I, k ≤ j) ∧
      ∑ k ∈ I, (b k - a k) ≤ b j - a i := by
    clear hdiam
    induction I using Finset.induction_on_max with
    | empty => exact Or.inl rfl
    | insert c s hc ih =>
      right
      have hcs : c ∉ s := fun h => lt_irrefl _ (hc c h)
      rcases ih (fun i hi j hj => hsep i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj)) with rfl | ⟨i, hi, j, hj, _, hle⟩
      · exact ⟨c, by simp, c, by simp, by simp, by simp⟩
      · refine ⟨i, Finset.mem_insert_of_mem hi, c, Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro k hk
          rcases Finset.mem_insert.1 hk with rfl | hk
          · exact le_rfl
          · exact (hc k hk).le
        · rw [Finset.sum_insert hcs]
          have := hsep j (Finset.mem_insert_of_mem hj) c (Finset.mem_insert_self _ _) (hc j hj)
          linarith
  rcases key with rfl | ⟨i, hi, j, hj, _, hle⟩
  · simpa using hD
  · exact hle.trans (hdiam i hi j hj)

/-- The construction. For every direction in which the points of `P` have different
projections, there are blocks `B i`, `i ∈ I`, of `g` points each, which are cut out by the disjoint
strips `a i ≤ f x ≤ b i`. They avoid `Z`, there are at least `⌊n / g⌋ - |Z|` of them, and the sum of the
widths is at most the diameter of `P \ Z`. -/
lemma exists_strips_aux {P Z : Finset Plane} {g : ℕ} (hg : 1 ≤ g) {f : Plane → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ dist x y) (hinj : Set.InjOn f P) :
    ∃ (I : Finset ℕ) (B : ℕ → Finset Plane) (a b : ℕ → ℝ),
      P.card / g ≤ I.card + Z.card ∧
      (∀ i ∈ I, B i ⊆ P \ Z) ∧
      (∀ i ∈ I, (B i).card = g) ∧
      (∀ i ∈ I, (B i : Set Plane) = (P : Set Plane) ∩ {x | a i ≤ f x ∧ f x ≤ b i}) ∧
      (∀ i ∈ I, a i ≤ b i) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → b i < a j) ∧
      ∑ i ∈ I, (b i - a i) ≤ diam (P \ Z) := by
  classical
  obtain ⟨T, hTmem, hTsurj, hTmono⟩ := exists_enum P f hinj
  set n := P.card with hn
  set m := n / g with hm
  have hmg : m * g ≤ n := Nat.div_mul_le_self n g
  have hTmono' : ∀ i j, i ≤ j → j < n → f (T i) ≤ f (T j) := fun i j hij hj => by
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hTmono i j h hj).le
  have hTinj : ∀ i j, i < n → j < n → T i = T j → i = j := fun i j hi hj hij => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (congrArg f hij) (hTmono i j h hj).ne
    · exact absurd (congrArg f hij) (hTmono j i h hi).ne'
  -- the indices of the points in the block number `i`
  have hidx : ∀ i < m, ∀ k < g, i * g + k < n := fun i hi k hk => by
    calc i * g + k < i * g + g := by omega
      _ = (i + 1) * g := by ring
      _ ≤ m * g := Nat.mul_le_mul_right g hi
      _ ≤ n := hmg
  let B : ℕ → Finset Plane := fun i => (Finset.range g).image fun k => T (i * g + k)
  let a : ℕ → ℝ := fun i => f (T (i * g))
  let b : ℕ → ℝ := fun i => f (T (i * g + (g - 1)))
  have hBmem : ∀ i < m, ∀ x ∈ B i, x ∈ P ∧ a i ≤ f x ∧ f x ≤ b i := by
    intro i hi x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hk
    exact ⟨hTmem _ (hidx i hi k hk), hTmono' _ _ (by omega) (hidx i hi k hk),
      hTmono' _ _ (by omega) (hidx i hi (g - 1) (by omega))⟩
  have hBcard : ∀ i < m, (B i).card = g := by
    intro i hi
    refine (Finset.card_image_of_injOn ?_).trans (Finset.card_range g)
    intro k hk l hl hkl
    have hk' : k < g := Finset.mem_range.1 (Finset.mem_coe.1 hk)
    have hl' : l < g := Finset.mem_range.1 (Finset.mem_coe.1 hl)
    have := hTinj _ _ (hidx i hi k hk') (hidx i hi l hl') hkl
    omega
  have hBdisj : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (B i) (B j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hxi
    obtain ⟨l, hl, hkl⟩ := Finset.mem_image.1 hxj
    rw [Finset.mem_range] at hk hl
    have h0 := hTinj _ _ (hidx j hj l hl) (hidx i hi k hk) hkl
    have h1 : (i * g + k) / g = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
    have h2 : (j * g + l) / g = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl, zero_add]
    exact hij (by rw [← h1, ← h2, h0])
  have hBstrip : ∀ i < m, (B i : Set Plane) = (P : Set Plane) ∩ {x | a i ≤ f x ∧ f x ≤ b i} := by
    intro i hi
    ext x
    constructor
    · intro hx
      obtain ⟨h1, h2, h3⟩ := hBmem i hi x hx
      exact ⟨h1, h2, h3⟩
    · rintro ⟨hxP, hx1, hx2⟩
      obtain ⟨j, hj, rfl⟩ := hTsurj x hxP
      have h0 : i * g < n := hidx i hi 0 (by omega)
      have h1 : i * g ≤ j := by
        by_contra hlt
        exact absurd hx1 (not_le.2 (hTmono j (i * g) (by omega) h0))
      have h2 : j ≤ i * g + (g - 1) := by
        by_contra hlt
        exact absurd hx2 (not_le.2 (hTmono (i * g + (g - 1)) j (by omega) hj))
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨j - i * g, Finset.mem_range.2 (by omega), ?_⟩)
      congr 1
      omega
  -- the blocks which avoid `Z`
  have hI : ∀ i ∈ (Finset.range m).filter (fun i => Disjoint (B i) Z), i < m ∧ Disjoint (B i) Z :=
    fun i hi => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
  have hBQ : ∀ i ∈ (Finset.range m).filter (fun i => Disjoint (B i) Z), B i ⊆ P \ Z := by
    intro i hi x hx
    obtain ⟨him, hiZ⟩ := hI i hi
    exact Finset.mem_sdiff.2 ⟨(hBmem i him x hx).1, Finset.disjoint_left.1 hiZ hx⟩
  have hfirst : ∀ i, T (i * g) ∈ B i := fun i =>
    Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩
  have hlast : ∀ i, T (i * g + (g - 1)) ∈ B i := fun i =>
    Finset.mem_image.2 ⟨g - 1, Finset.mem_range.2 (by omega), rfl⟩
  have hsep : ∀ i ∈ (Finset.range m).filter (fun i => Disjoint (B i) Z),
      ∀ j ∈ (Finset.range m).filter (fun i => Disjoint (B i) Z), i < j → b i < a j := by
    intro i hi j hj hij
    refine hTmono _ _ ?_ (hidx j (hI j hj).1 0 (by omega))
    calc i * g + (g - 1) < (i + 1) * g := by rw [Nat.add_mul]; omega
      _ ≤ j * g := Nat.mul_le_mul_right g hij
  refine ⟨(Finset.range m).filter (fun i => Disjoint (B i) Z), B, a, b,
    ?_, hBQ, fun i hi => hBcard i (hI i hi).1, fun i hi => hBstrip i (hI i hi).1, ?_, hsep, ?_⟩
  · -- at most `|Z|` blocks contain a point of `Z`
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range m)
      (fun i => Disjoint (B i) Z)
    have hbad : ((Finset.range m).filter (fun i => ¬ Disjoint (B i) Z)).card ≤ Z.card := by
      have hex : ∀ i : ℕ, ∃ z : Plane, ¬ Disjoint (B i) Z → z ∈ B i ∧ z ∈ Z := by
        intro i
        by_cases h : Disjoint (B i) Z
        · exact ⟨0, fun h' => absurd h h'⟩
        · obtain ⟨z, h1, h2⟩ := Finset.not_disjoint_iff.1 h
          exact ⟨z, fun _ => ⟨h1, h2⟩⟩
      choose c hc using hex
      refine Finset.card_le_card_of_injOn c
        (fun i hi => (hc i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2).2) ?_
      intro i hi j hj hij
      have hi' := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      have hj' := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
      by_contra hne
      refine Finset.disjoint_left.1 (hBdisj i (Finset.mem_range.1 hi'.1) j
        (Finset.mem_range.1 hj'.1) hne) (hc i hi'.2).1 ?_
      rw [hij]
      exact (hc j hj'.2).1
    rw [Finset.card_range] at hsplit
    omega
  · intro i hi
    exact hTmono' _ _ (by omega) (hidx i (hI i hi).1 (g - 1) (by omega))
  · refine sum_widths_le (diam_nonneg _) (fun i hi j hj hij => (hsep i hi j hj hij).le) ?_
    intro i hi j hj
    exact ((le_abs_self _).trans (hf _ _)).trans
      (dist_le_diam (hBQ j hj (hlast j)) (hBQ i hi (hfirst i)))

open Classical in
/--
---
conclusion: Lax363997.Strips.exists_strips
---
The points of $P$ are ordered by the value of $\langle p,u\rangle$ and divided into blocks of $g$ consecutive
points. For each block the smallest strip which contains it is taken, and the strips which contain a point of $Z$
are discarded.
-/
theorem Strips.exists_strips {P Z : Finset Plane} (hZP : Z ⊆ P) {g : ℕ} (hg : 2 ≤ g) {u : Plane}
    (hu : ‖u‖ = 1) (hinj : Set.InjOn (fun p : Plane => inner ℝ p u) P) :
    ∃ (s : ℕ) (a b : Fin s → ℝ),
      P.card / g ≤ s + Z.card ∧
      (∀ i, a i ≤ b i) ∧
      (∀ i j, i ≠ j → Disjoint (strip u (a i) (b i)) (strip u (a j) (b j))) ∧
      (∀ i, (P.filter (· ∈ strip u (a i) (b i))).card = g) ∧
      (∀ i, ∀ z ∈ Z, z ∉ strip u (a i) (b i)) ∧
      ∑ i, (b i - a i) ≤ diam (P \ Z) := by
  have hf : ∀ x y : Plane, |inner ℝ x u - inner ℝ y u| ≤ dist x y := by
    intro x y
    rw [← inner_sub_left, dist_eq_norm]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hu, mul_one])
  obtain ⟨I, B, a, b, hcard, hBQ, hBcard, hB, hab, hsep, hsum⟩ :=
    exists_strips_aux (Z := Z) (by omega : 1 ≤ g) hf hinj
  -- the strips are numbered from `0` to `s - 1`
  let e := I.equivFin
  have hmem : ∀ i, (e.symm i : ℕ) ∈ I := fun i => (e.symm i).2
  refine ⟨I.card, fun i => a (e.symm i), fun i => b (e.symm i), hcard, fun i => hab _ (hmem i),
    ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hne : (e.symm i : ℕ) ≠ e.symm j := fun h => hij (e.symm.injective (Subtype.ext h))
    rw [Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hsep _ (hmem i) _ (hmem j) h]
    · linarith [hsep _ (hmem j) _ (hmem i) h]
  · intro i
    rw [← hBcard _ (hmem i)]
    congr 1
    ext x
    rw [Finset.mem_filter]
    exact (Set.ext_iff.1 (hB _ (hmem i)) x).symm
  · intro i z hz hzs
    have h1 : z ∈ B (e.symm i) := (Set.ext_iff.1 (hB _ (hmem i)) z).2 ⟨hZP hz, hzs⟩
    exact (Finset.mem_sdiff.1 (hBQ _ (hmem i) h1)).2 hz
  · refine le_of_eq_of_le ?_ hsum
    rw [← Finset.sum_coe_sort I fun i => b i - a i]
    exact Equiv.sum_comp e.symm fun i : I => b i - a i

end Lax363997Proofs
