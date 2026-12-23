import Lax363997.EmptyPentagon
import Lax363997Proofs.HarborthClauses
import Lax363997Proofs.Slopes

/-!
# Harborth's theorem

Every set of 10 points in general position has a 5-hole (H. Harborth, *Konvexe Fünfecke in ebenen
Punktmengen*, Elem. Math. 33 (1978), 116-118).

The proof is by computer. Let `q 0` be the leftmost point, and let `q 1, …, q 9` be the other
points, sorted by the slopes of the lines through `q 0`. We use propositional variables for the
statements "`q a`, `q b`, `q c` are oriented counterclockwise", "no point lies in the triangle
`q a, q b, q c`" and "`q p` lies in the triangle `q a, q b, q c`", where `a < b < c`. The function
`lits` lists clauses which hold if there is no 5-hole (`lits_sound`). They contradict each other;
this is shown by the resolution proof in `HarborthData.lean`, which is checked by the kernel
(`run_eq`).
-/

namespace Lax363997Proofs.Harborth

open Finset Lax363997.PointSets Lax363997.GeneratedHoles

/-! ### The assignment -/

variable {q : ℕ → Plane}

/-- The triples, sorted by their numbers. -/
def triples : List (ℕ × ℕ × ℕ) :=
  (List.range 10).flatMap fun c => (List.range c).flatMap fun b => (List.range b).map fun a =>
    (a, b, c)

/-- The triple with a given number. -/
def dec (x : ℕ) : ℕ × ℕ × ℕ := triples.getD x (0, 0, 0)

theorem dec_tri {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 10) :
    dec (tri a b c) = (a, b, c) ∧ tri a b c < 120 := by
  have key : ∀ c < 10, ∀ b < c, ∀ a < b, dec (tri a b c) = (a, b, c) ∧ tri a b c < 120 := by
    decide +kernel
  exact key c hc b hbc a hab

/-- The truth value of a variable. -/
def val (q : ℕ → Plane) (x : ℕ) : Prop :=
  if x < 120 then 0 < cr (q (dec x).1) (q (dec x).2.1) (q (dec x).2.2)
  else if x < 240 then ∀ p < 10, ¬ Ins (q p) (q (dec (x - 120)).1) (q (dec (x - 120)).2.1)
    (q (dec (x - 120)).2.2)
  else if (x - 240) % 2 = 0 then Ins (q (dec ((x - 240) / 20)).2.1) (q (dec ((x - 240) / 20)).1)
    (q (dec ((x - 240) / 20)).2.2) (q ((x - 240) / 2 % 10))
  else Ins (q (dec ((x - 240) / 20)).2.2) (q (dec ((x - 240) / 20)).1)
    (q (dec ((x - 240) / 20)).2.1) (q ((x - 240) / 2 % 10))

theorem val_tri {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 10) :
    val q (tri a b c) ↔ 0 < cr (q a) (q b) (q c) := by
  obtain ⟨h1, h2⟩ := dec_tri hab hbc hc
  unfold val
  rw [if_pos h2, h1]

theorem val_empty {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 10) :
    val q (120 + tri a b c) ↔ ∀ p < 10, ¬ Ins (q p) (q a) (q b) (q c) := by
  obtain ⟨h1, h2⟩ := dec_tri hab hbc hc
  unfold val
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, h1]

theorem val_inside {p a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 10) (hap : a < p)
    (hpc : p < c) (hpb : p ≠ b) :
    val q (inside p a b c) ↔ Ins (q p) (q a) (q b) (q c) := by
  unfold inside
  split_ifs with h
  · obtain ⟨h1, h2⟩ := dec_tri hap h (hbc.trans hc)
    unfold val
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (240 + 2 * (10 * tri a p b + c) - 240) / 20 = tri a p b by omega,
      show (240 + 2 * (10 * tri a p b + c) - 240) / 2 % 10 = c by omega, h1]
  · obtain ⟨h1, h2⟩ := dec_tri hab (by omega : b < p) (hpc.trans hc)
    unfold val
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show (240 + 2 * (10 * tri a b p + c) + 1 - 240) / 20 = tri a b p by omega,
      show (240 + 2 * (10 * tri a b p + c) + 1 - 240) / 2 % 10 = c by omega, h1]

/-- The meaning of the literal `sorted x y z`. -/
theorem val_sorted (hq : Conf 10 q) {x y z : ℕ} (hx : x < 10) (hy : y < 10) (hz : z < 10)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((val q (sorted x y z).1 ↔ (sorted x y z).2 = true) ↔ 0 < cr (q x) (q y) (q z)) ∧
      (val q (120 + (sorted x y z).1) ↔ ∀ p < 10, ¬ Ins (q p) (q x) (q y) (q z)) := by
  have key : ∀ {t : ℝ}, t ≠ 0 → ((0 < t ↔ False) ↔ 0 < -t) := fun {t} ht => by
    rw [iff_false, not_lt, neg_pos]
    exact ⟨fun h => lt_of_le_of_ne h ht, le_of_lt⟩
  unfold sorted
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨by simp [val_tri h1 h2 hz], val_empty h1 h2 hz⟩
  · have h6 : z < y := by omega
    refine ⟨?_, (val_empty h3 h6 hy).trans (forall₂_congr fun p _ => not_congr
      ⟨fun h => h.swap.rot, fun h => h.swap.rot⟩)⟩
    simp only [val_tri h3 h6 hy]
    rw [key (hq.ne hx hz hy hxz hxy hyz.symm), ← cr_swap']
  · have h6 : z < x := by omega
    refine ⟨?_, (val_empty h6 h1 hy).trans (forall₂_congr fun p _ => not_congr
      ⟨fun h => h.rot, fun h => h.rot.rot⟩)⟩
    simp [val_tri h6 h1 hy, cr_rot]
  · have h6 : y < x := by omega
    refine ⟨?_, (val_empty h6 h4 hz).trans (forall₂_congr fun p _ => not_congr
      ⟨fun h => h.swap, fun h => h.swap⟩)⟩
    simp only [val_tri h6 h4 hz]
    rw [key (hq.ne hy hx hz hxy.symm hyz hxz), ← cr_swap]
  · have h6 : z < x := by omega
    refine ⟨?_, (val_empty h5 h6 hx).trans (forall₂_congr fun p _ => not_congr
      ⟨fun h => h.rot.rot, fun h => h.rot⟩)⟩
    simp [val_tri h5 h6 hx, cr_rot]
  · have h6 : z < y := by omega
    have h7 : y < x := by omega
    refine ⟨?_, (val_empty h6 h7 hx).trans (forall₂_congr fun p _ => not_congr
      ⟨fun h => h.swap.rot.rot, fun h => h.swap.rot.rot⟩)⟩
    simp only [val_tri h6 h7 hx]
    rw [key (hq.ne hz hy hx hyz.symm hxz.symm hxy.symm), ← cr_swap, cr_rot]

/-! ### The clauses hold -/

theorem sig_aux {x y z u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : y * v = x * u + z * w) (b : Bool) :
    (0 < x ↔ b = true) ∨ (0 < y ↔ (!b) = true) ∨ (0 < z ↔ b = true) := by
  cases b
  · simp only [Bool.false_eq_true, iff_false, Bool.not_false, iff_true, not_lt]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have := mul_pos h1 hu
    have := mul_pos h3 hw
    have := mul_nonneg (neg_nonneg.2 h2) hv.le
    linarith
  · simp only [Bool.not_true, Bool.false_eq_true, iff_false, iff_true, not_lt]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have := mul_nonneg (neg_nonneg.2 h1) hu.le
    have := mul_nonneg (neg_nonneg.2 h3) hw.le
    have := mul_pos h2 hv
    linarith

/-- The clauses of the first kind hold. -/
theorem sig_sound (hq : Conf 10 q) {a b c d : ℕ} (h0 : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < 10) (s : Bool) (i : ℕ) :
    ∃ x ∈ sig s i a b c d, (val q x.1 ↔ x.2 = true) := by
  have pab := hq.pos h0 hab (by omega)
  have pac := hq.pos h0 (hab.trans hbc) (by omega)
  have pad := hq.pos h0 (hab.trans (hbc.trans hcd)) hd
  have pbc := hq.pos (h0.trans hab) hbc (by omega)
  have pbd := hq.pos (h0.trans hab) (hbc.trans hcd) hd
  have pcd := hq.pos (h0.trans (hab.trans hbc)) hcd hd
  have v1 : val q (tri a b c) ↔ _ := val_tri hab hbc (by omega)
  have v2 : val q (tri a b d) ↔ _ := val_tri hab (hbc.trans hcd) hd
  have v3 : val q (tri a c d) ↔ _ := val_tri (hab.trans hbc) hcd hd
  have v4 : val q (tri b c d) ↔ _ := val_tri hbc hcd hd
  unfold sig
  split
  · rcases sig_aux (x := cr (q a) (q b) (q d)) (y := cr (q a) (q c) (q d))
      (z := cr (q b) (q c) (q d)) pcd pbd pad (by unfold cr; ring) s with h | h | h
    · exact ⟨(tri a b d, s), by simp, v2.trans h⟩
    · exact ⟨(tri a c d, !s), by simp, v3.trans h⟩
    · exact ⟨(tri b c d, s), by simp, v4.trans h⟩
  · rcases sig_aux (x := cr (q a) (q b) (q c)) (y := cr (q a) (q c) (q d))
      (z := cr (q b) (q c) (q d)) pcd pbc pac (by unfold cr; ring) s with h | h | h
    · exact ⟨(tri a b c, s), by simp, v1.trans h⟩
    · exact ⟨(tri a c d, !s), by simp, v3.trans h⟩
    · exact ⟨(tri b c d, s), by simp, v4.trans h⟩
  · rcases sig_aux (x := cr (q a) (q b) (q c)) (y := cr (q a) (q b) (q d))
      (z := cr (q b) (q c) (q d)) pbd pbc pab (by unfold cr; ring) s with h | h | h
    · exact ⟨(tri a b c, s), by simp, v1.trans h⟩
    · exact ⟨(tri a b d, !s), by simp, v2.trans h⟩
    · exact ⟨(tri b c d, s), by simp, v4.trans h⟩
  · rcases sig_aux (x := cr (q a) (q b) (q c)) (y := cr (q a) (q b) (q d))
      (z := cr (q a) (q c) (q d)) pad pac pab (by unfold cr; ring) s with h | h | h
    · exact ⟨(tri a b c, s), by simp, v1.trans h⟩
    · exact ⟨(tri a b d, !s), by simp, v2.trans h⟩
    · exact ⟨(tri a c d, s), by simp, v3.trans h⟩

theorem neg_iff {v : Prop} {b : Bool} (h : ¬ (v ↔ (!b) = true)) : v ↔ b = true := by
  cases b <;> simpa using h

/-- If there is no 5-hole, then all clauses hold. -/
theorem lits_sound (hq : Conf 10 q)
    (hole : ∀ a b c d e : ℕ, a < 10 → b < 10 → c < 10 → d < 10 → e < 10 → [a, b, c, d, e].Nodup →
      0 < cr (q a) (q b) (q c) → 0 < cr (q a) (q b) (q d) → 0 < cr (q a) (q b) (q e) →
      0 < cr (q a) (q c) (q d) → 0 < cr (q a) (q c) (q e) → 0 < cr (q a) (q d) (q e) →
      0 < cr (q b) (q c) (q d) → 0 < cr (q b) (q c) (q e) → 0 < cr (q b) (q d) (q e) →
      0 < cr (q c) (q d) (q e) → (∀ p < 10, ¬ Ins (q p) (q a) (q b) (q c)) →
      (∀ p < 10, ¬ Ins (q p) (q a) (q c) (q d)) → (∀ p < 10, ¬ Ins (q p) (q a) (q d) (q e)) →
      False)
    (code : ℕ) (hne : lits code ≠ []) : ∃ x ∈ lits code, (val q x.1 ↔ x.2 = true) := by
  revert hne
  unfold lits
  have he : code % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hd : code / 10 % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hc : code / 100 % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hb : code / 1000 % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have ha : code / 10000 % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize code % 10 = e at *
  generalize code / 10 % 10 = d at *
  generalize code / 100 % 10 = c at *
  generalize code / 1000 % 10 = b at *
  generalize code / 10000 % 10 = a at *
  generalize code / 100000 % 10 = s
  dsimp only
  split
  · split_ifs with h
    · exact fun _ => sig_sound hq h.1 h.2.1 h.2.2.1 h.2.2.2 he _ _
    · exact fun h => absurd rfl h
  · split_ifs with h
    · intro _
      by_cases h1 : ∀ p < 10, ¬ Ins (q p) (q c) (q d) (q e)
      · exact ⟨_, List.mem_cons_self, iff_of_true ((val_empty h.1 h.2 he).2 h1) rfl⟩
      · push Not at h1
        obtain ⟨p, hp, h1⟩ := h1
        obtain ⟨h2, h3, h4⟩ := ins_between hq h.1 h.2 he hp h1
        refine ⟨(inside p c d e, true), List.mem_cons_of_mem _ (List.mem_map.2 ⟨p,
          List.mem_filter.2 ⟨List.mem_range.2 hp, by simp [h2, h3, h4]⟩, rfl⟩), ?_⟩
        exact iff_of_true ((val_inside h.1 h.2 he h2 h3 h4).2 h1) rfl
    · exact fun h => absurd rfl h
  · split_ifs with h h'
    · intro _
      obtain ⟨hbc, hcd, hbe, hed, hec⟩ := h
      by_cases h1 : Ins (q e) (q b) (q c) (q d)
      swap
      · exact ⟨_, List.mem_cons_self,
          iff_of_false (fun h => h1 ((val_inside hbc hcd hd hbe hed hec).1 h)) (by simp)⟩
      have v1 : val q (tri b c d) ↔ _ := val_tri hbc hcd hd
      have v2 : val q (tri b e d) ↔ _ := val_tri hbe hed hd
      have v3 : val q (tri b e c) ↔ _ := val_tri hbe h' hc
      have e1 := cr_add (q b) (q c) (q d) (q e)
      have e2 : cr (q d) (q b) (q e) = cr (q b) (q e) (q d) := (cr_rot _ _ _).symm
      have e3 := cr_swap' (q b) (q c) (q e)
      unfold Ins at h1
      split
      · rcases h1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
        · exact ⟨(tri b e d, true), by simp, iff_of_true (v2.2 (by linarith)) rfl⟩
        · exact ⟨(tri b c d, false), by simp,
            iff_of_false (fun h => by have := v1.1 h; linarith) (by simp)⟩
      · rcases h1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
        · exact ⟨(tri b c d, true), by simp, iff_of_true (v1.2 (by linarith)) rfl⟩
        · exact ⟨(tri b e d, false), by simp,
            iff_of_false (fun h => by have := v2.1 h; linarith) (by simp)⟩
      · rcases h1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
        · exact ⟨(tri b e c, false), by simp,
            iff_of_false (fun h => by have := v3.1 h; linarith) (by simp)⟩
        · exact ⟨(tri b c d, false), by simp,
            iff_of_false (fun h => by have := v1.1 h; linarith) (by simp)⟩
      · rcases h1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
        · exact ⟨(tri b c d, true), by simp, iff_of_true (v1.2 (by linarith)) rfl⟩
        · exact ⟨(tri b e c, true), by simp, iff_of_true (v3.2 (by linarith)) rfl⟩
    · intro _
      obtain ⟨hbc, hcd, hbe, hed, hec⟩ := h
      have hce : c < e := by omega
      by_cases h1 : Ins (q e) (q b) (q c) (q d)
      swap
      · exact ⟨_, List.mem_cons_self,
          iff_of_false (fun h => h1 ((val_inside hbc hcd hd hbe hed hec).1 h)) (by simp)⟩
      have v1 : val q (tri b c d) ↔ _ := val_tri hbc hcd hd
      have v2 : val q (tri b e d) ↔ _ := val_tri hbe hed hd
      have v3 : val q (tri c e d) ↔ _ := val_tri hce hed hd
      have e1 := cr_add (q b) (q c) (q d) (q e)
      have e2 : cr (q d) (q b) (q e) = cr (q b) (q e) (q d) := (cr_rot _ _ _).symm
      have e3 := cr_swap' (q c) (q d) (q e)
      unfold Ins at h1
      split
      · rcases h1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
        · exact ⟨(tri b e d, true), by simp, iff_of_true (v2.2 (by linarith)) rfl⟩
        · exact ⟨(tri b c d, false), by simp,
            iff_of_false (fun h => by have := v1.1 h; linarith) (by simp)⟩
      · rcases h1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
        · exact ⟨(tri b c d, true), by simp, iff_of_true (v1.2 (by linarith)) rfl⟩
        · exact ⟨(tri b e d, false), by simp,
            iff_of_false (fun h => by have := v2.1 h; linarith) (by simp)⟩
      · rcases h1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
        · exact ⟨(tri c e d, false), by simp,
            iff_of_false (fun h => by have := v3.1 h; linarith) (by simp)⟩
        · exact ⟨(tri b c d, false), by simp,
            iff_of_false (fun h => by have := v1.1 h; linarith) (by simp)⟩
      · rcases h1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
        · exact ⟨(tri b c d, true), by simp, iff_of_true (v1.2 (by linarith)) rfl⟩
        · exact ⟨(tri c e d, true), by simp, iff_of_true (v3.2 (by linarith)) rfl⟩
    · exact fun h => absurd rfl h
  · split_ifs with h
    · intro _
      by_contra hcon
      replace hcon := fun x hx hv => hcon ⟨x, hx, hv⟩
      generalize hL : [neg (sorted a b c), neg (sorted a b d), neg (sorted a b e),
        neg (sorted a c d), neg (sorted a c e), neg (sorted a d e), neg (sorted b c d),
        neg (sorted b c e), neg (sorted b d e), neg (sorted c d e), (120 + (sorted a b c).1, false),
        (120 + (sorted a c d).1, false), (120 + (sorted a d e).1, false)] = L at hcon
      have N : ∀ y : ℕ × Bool, neg y ∈ L → (val q y.1 ↔ y.2 = true) := fun y hy =>
        neg_iff (hcon _ hy)
      have E : ∀ m, (m, false) ∈ L → val q m := fun m hm => by simpa using hcon _ hm
      have h1 := h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true] at h1
      obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := h1
      subst hL
      exact hole a b c d e ha hb hc hd he h
        ((val_sorted hq ha hb hc ab ac bc).1.1 (N _ (by simp)))
        ((val_sorted hq ha hb hd ab ad bd).1.1 (N _ (by simp)))
        ((val_sorted hq ha hb he ab ae be).1.1 (N _ (by simp)))
        ((val_sorted hq ha hc hd ac ad cd).1.1 (N _ (by simp)))
        ((val_sorted hq ha hc he ac ae ce).1.1 (N _ (by simp)))
        ((val_sorted hq ha hd he ad ae de).1.1 (N _ (by simp)))
        ((val_sorted hq hb hc hd bc bd cd).1.1 (N _ (by simp)))
        ((val_sorted hq hb hc he bc be ce).1.1 (N _ (by simp)))
        ((val_sorted hq hb hd he bd be de).1.1 (N _ (by simp)))
        ((val_sorted hq hc hd he cd ce de).1.1 (N _ (by simp)))
        ((val_sorted hq ha hb hc ab ac bc).2.1 (E _ (by simp)))
        ((val_sorted hq ha hc hd ac ad cd).2.1 (E _ (by simp)))
        ((val_sorted hq ha hd he ad ae de).2.1 (E _ (by simp)))
    · exact fun h => absurd rfl h
  · split_ifs with h
    · exact fun _ => ⟨_, List.mem_cons_self,
        iff_of_true ((val_tri h.1 h.2 he).2 (hq.pos h.1 h.2 he)) rfl⟩
    · exact fun h => absurd rfl h
  · exact fun h => absurd rfl h

/-! ### Five points in convex position -/

/-- The line through the neighbours `u` and `w` separates the vertex `x` from the other points. -/
theorem not_mem_hull (u w x : Plane) {y z : Plane} {S : Set Plane}
    (hS : ∀ s ∈ S, s = x ∨ s = u ∨ s = w ∨ s = y ∨ s = z) (hx : 0 < cr u x w)
    (hy : 0 < cr u w y) (hz : 0 < cr u w z) : x ∉ convexHull ℝ (S \ {x}) := by
  intro hm
  have h : 0 ≤ cr u w x := hull_side u w (fun s hs => by
    rcases hS s hs.1 with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hs.2
    · exact (cr_self' _ _).ge
    · exact (cr_self _ _).ge
    · exact hy.le
    · exact hz.le) hm
  rw [cr_swap'] at h
  linarith

open Classical in
/-- Five points in convex position form a 5-hole if three triangles are empty. -/
theorem pentagon {Q : Finset Plane} (hQ : GeneralPosition Q) {a b c d e : Plane} (ha : a ∈ Q)
    (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q) (he : e ∈ Q) (abc : 0 < cr a b c) (abd : 0 < cr a b d)
    (abe : 0 < cr a b e) (acd : 0 < cr a c d) (ace : 0 < cr a c e) (ade : 0 < cr a d e)
    (bcd : 0 < cr b c d) (bce : 0 < cr b c e) (bde : 0 < cr b d e) (cde : 0 < cr c d e)
    (h1 : ∀ p ∈ Q, ¬ Ins p a b c) (h2 : ∀ p ∈ Q, ¬ Ins p a c d) (h3 : ∀ p ∈ Q, ¬ Ins p a d e) :
    IsHole 5 Q {a, b, c, d, e} := by
  have ne₁ : ∀ {x y z : Plane}, 0 < cr x y z → x ≠ y := fun h h' => by
    rw [h', cr_self''] at h; exact lt_irrefl _ h
  have ne₂ : ∀ {x y z : Plane}, 0 < cr x y z → x ≠ z := fun h h' => by
    rw [h', cr_self'] at h; exact lt_irrefl _ h
  have ne₃ : ∀ {x y z : Plane}, 0 < cr x y z → y ≠ z := fun h h' => by
    rw [h', cr_self] at h; exact lt_irrefl _ h
  have hsub : ({a, b, c, d, e} : Finset Plane) ⊆ Q := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hsub, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_singleton]
    · simpa using ne₃ cde
    · simpa using ⟨ne₁ cde, ne₂ cde⟩
    · simpa using ⟨ne₁ bcd, ne₂ bcd, ne₂ bce⟩
    · simpa using ⟨ne₁ abc, ne₂ abc, ne₂ abd, ne₂ abe⟩
  · have key : ConvexIndependent ℝ
        ((↑) : (({a, b, c, d, e} : Finset Plane) : Set Plane) → Plane) := by
      rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
      intro x hx
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx | hx | hx <;> subst hx
      · refine not_mem_hull e b x (y := c) (z := d) (fun s hs => ?_) ?_ ?_ ?_
        · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          tauto
        · rwa [← cr_rot]
        · rwa [← cr_rot]
        · rwa [← cr_rot]
      · refine not_mem_hull a c x (y := d) (z := e) (fun s hs => ?_) abc acd ace
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        tauto
      · refine not_mem_hull b d x (y := a) (z := e) (fun s hs => ?_) bcd ?_ bde
        · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          tauto
        · rwa [cr_rot]
      · refine not_mem_hull c e x (y := a) (z := b) (fun s hs => ?_) cde ?_ ?_
        · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          tauto
        · rwa [cr_rot]
        · rwa [cr_rot]
      · refine not_mem_hull d a x (y := b) (z := c) (fun s hs => ?_) ?_ ?_ ?_
        · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          tauto
        · rwa [cr_rot]
        · rwa [← cr_rot]
        · rwa [← cr_rot]
    exact key
  · intro p hp hpH
    by_contra hcon
    simp only [mem_insert, mem_singleton, not_or] at hcon
    obtain ⟨pa, pb, pc, pd, pe⟩ := hcon
    have side : ∀ u w : Plane, u ∈ Q → w ∈ Q → u ≠ w → u ≠ p → w ≠ p →
        (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e → 0 ≤ cr u w x) → 0 < cr u w p := by
      intro u w hu hw huw hup hwp h
      refine lt_of_le_of_ne (hull_side u w (fun x hx => h x ?_) hpH)
        (cr_ne_zero hQ hu hw hp huw hup hwp).symm
      simpa using hx
    have s1 : 0 < cr a b p := side a b ha hb (ne₁ abc) (Ne.symm pa) (Ne.symm pb) (by
      rintro x (rfl | rfl | rfl | rfl | rfl)
      exacts [(cr_self' _ _).ge, (cr_self _ _).ge, abc.le, abd.le, abe.le])
    have s2 : 0 < cr b c p := side b c hb hc (ne₁ bcd) (Ne.symm pb) (Ne.symm pc) (by
      rintro x (rfl | rfl | rfl | rfl | rfl)
      exacts [by rw [cr_rot]; exact abc.le, (cr_self' _ _).ge, (cr_self _ _).ge, bcd.le, bce.le])
    have s3 : 0 < cr c d p := side c d hc hd (ne₁ cde) (Ne.symm pc) (Ne.symm pd) (by
      rintro x (rfl | rfl | rfl | rfl | rfl)
      exacts [by rw [cr_rot]; exact acd.le, by rw [cr_rot]; exact bcd.le, (cr_self' _ _).ge,
        (cr_self _ _).ge, cde.le])
    have s4 : 0 < cr d e p := side d e hd he (ne₃ cde) (Ne.symm pd) (Ne.symm pe) (by
      rintro x (rfl | rfl | rfl | rfl | rfl)
      exacts [by rw [cr_rot]; exact ade.le, by rw [cr_rot]; exact bde.le,
        by rw [cr_rot]; exact cde.le, (cr_self' _ _).ge, (cr_self _ _).ge])
    have s5 : 0 < cr e a p := side e a he ha (ne₂ ade).symm (Ne.symm pe) (Ne.symm pa) (by
      rintro x (rfl | rfl | rfl | rfl | rfl)
      exacts [(cr_self _ _).ge, by rw [← cr_rot]; exact abe.le, by rw [← cr_rot]; exact ace.le,
        by rw [← cr_rot]; exact ade.le, (cr_self' _ _).ge])
    have n2 := cr_ne_zero hQ ha hc hp (ne₂ abc) (Ne.symm pa) (Ne.symm pc)
    have n3 := cr_ne_zero hQ ha hd hp (ne₂ abd) (Ne.symm pa) (Ne.symm pd)
    rcases lt_or_gt_of_ne n2 with h | h
    · exact h1 p hp (Or.inl ⟨s1, s2, by rw [cr_swap]; linarith⟩)
    · rcases lt_or_gt_of_ne n3 with h' | h'
      · exact h2 p hp (Or.inl ⟨h, s3, by rw [cr_swap]; linarith⟩)
      · exact h3 p hp (Or.inl ⟨h', s4, s5⟩)

/-! ### Harborth's theorem -/

end Harborth

open Harborth Lax363997.PointSets in
/--
---
conclusion: Lax363997.EmptyPentagon.exists_five_hole
---
The points are sorted around the leftmost point. The orientations of the triples and the relation "a point lies in a
triangle" satisfy $1395$ clauses if there is no $5$-hole. A resolution proof with $631$ steps, which is checked by the
kernel, shows that these clauses contradict each other.
-/
theorem EmptyPentagon.exists_five_hole {Q : Finset Plane} (hQ : GeneralPosition Q) (h10 : Q.card = 10) :
    ∃ H, IsHole 5 Q H := by
  classical
  obtain ⟨q, hq, hm, hs, -⟩ := exists_conf hQ (Finset.card_pos.1 (by omega))
  rw [h10] at hq hm hs
  by_contra hno
  refine Resolution.run_sound run_eq (val q) fun c hc => lits_sound hq ?_ c hc
  intro a b c d e ha hb hc hd he _ abc abd abe acd ace ade bcd bce bde cde h1 h2 h3
  have T : ∀ {x y z : Plane}, (∀ p < 10, ¬ Ins (q p) x y z) → ∀ p ∈ Q, ¬ Ins p x y z := by
    intro x y z h p hp
    obtain ⟨i, hi, rfl⟩ := hs p hp
    exact h i hi
  exact hno ⟨_, pentagon hQ (hm a ha) (hm b hb) (hm c hc) (hm d hd) (hm e he) abc abd abe acd ace
    ade bcd bce bde cde (T h1) (T h2) (T h3)⟩

end Lax363997Proofs

