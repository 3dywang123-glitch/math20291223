import Mathlib.Tactic

/-!
# A checker for resolution proofs

A clause is a pair of natural numbers `p`, `n`; the binary digits of `p` are the variables which
occur positively, those of `n` the variables which occur negatively. The variable `i` belongs to the
digit with the number `i + 32`. The function `run` computes with clauses, and `run_sound` shows: if `run`
returns `true`, then the given clauses cannot all be satisfied. The kernel of Lean evaluates `run`; no
other program is trusted.

The functions are written in continuation passing style and force the numbers that they compute. The last 32
binary digits of `p` and `n` have no meaning. They are filled with varying numbers, because the kernel
computes hash values from the last digits of a number, and its tables are slow if many of these values are equal.
-/

namespace Lax363997Proofs.Resolution

/-- The assignment `v` satisfies a literal of the clause whose negation is not in the clause. -/
def Sat (v : ℕ → Prop) (p n : ℕ) : Prop :=
  ∃ i, (p.testBit (i + 32) = true ∧ n.testBit (i + 32) = false ∧ v i) ∨
    (n.testBit (i + 32) = true ∧ p.testBit (i + 32) = false ∧ ¬ v i)

theorem testBit_of_shiftRight {x : ℕ} (hx : x >>> 32 = 0) (i : ℕ) : x.testBit (i + 32) = false := by
  have h : (x >>> 32).testBit i = false := by rw [hx, Nat.zero_testBit]
  rwa [Nat.testBit_shiftRight, Nat.add_comm] at h

/-- The empty clause is not satisfied. -/
theorem not_sat_empty (v : ℕ → Prop) {p n : ℕ} (hp : p >>> 32 = 0) (hn : n >>> 32 = 0) : ¬ Sat v p n := by
  rintro ⟨i, h | h⟩
  · rw [testBit_of_shiftRight hp i] at h
    simp at h
  · rw [testBit_of_shiftRight hn i] at h
    simp at h

/-- Resolution. The numbers `r` and `s` only change the last 32 digits. -/
theorem Sat.resolve {v : ℕ → Prop} {p n p' n' m : ℕ} (r s : ℕ) (h : Sat v p n) (h' : Sat v p' n')
    (hm : m = ((p &&& n') ||| (n &&& p')) >>> 32) (h1 : m = 1 <<< m.log2) :
    Sat v ((p ||| p') ^^^ (m <<< 32 ^^^ r % 4294967296)) ((n ||| n') ^^^ (m <<< 32 ^^^ s % 4294967296)) := by
  have h0 : ∀ i, m.testBit i = decide (m.log2 = i) := by
    intro i
    rw [h1, Nat.one_shiftLeft, Nat.testBit_two_pow, ← Nat.one_shiftLeft, ← h1]
  have hb : ∀ i, ((p.testBit (i + 32) && n'.testBit (i + 32)) ||
      (n.testBit (i + 32) && p'.testBit (i + 32))) = decide (m.log2 = i) := by
    intro i
    rw [← h0, hm, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.add_comm 32]
  have h2 : ∀ x r i : ℕ, (x ^^^ (m <<< 32 ^^^ r % 4294967296)).testBit (i + 32) =
      (x.testBit (i + 32) ^^ decide (m.log2 = i)) := by
    intro x r i
    have h3 : (r % 4294967296).testBit (i + 32) = false :=
      Nat.testBit_lt_two_pow ((Nat.mod_lt r (by norm_num)).trans_le (by
        calc 4294967296 = 2 ^ 32 := by norm_num
          _ ≤ 2 ^ (i + 32) := Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.testBit_xor, Nat.testBit_xor, h3, Nat.testBit_shiftLeft, ← h0]
    simp
  generalize m.log2 = e at hb h2
  clear hm h1 h0
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  have hbi := hb i
  have hbj := hb j
  by_cases ei : e = i
  · by_cases ej : e = j
    · subst ei
      rw [← ej] at hj
      simp only [decide_true] at hbi
      exfalso
      clear hb h2 hbj ej
      rcases hi with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rcases hj with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;>
        simp_all
    · refine ⟨j, ?_⟩
      simp only [ej, decide_false] at hbj
      simp only [Nat.testBit_or, h2, ej, decide_false, Bool.xor_false]
      rcases hj with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · left; simp_all
      · right; simp_all
  · refine ⟨i, ?_⟩
    simp only [ei, decide_false] at hbi
    simp only [Nat.testBit_or, h2, ei, decide_false, Bool.xor_false]
    rcases hi with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · left; simp_all
    · right; simp_all

/-! ### Storage for clauses -/

/-- Binary trees with clauses at the leaves. -/
inductive Tree where
  | nil
  | leaf (p n : ℕ)
  | node (l r : Tree)

/-- All clauses in the tree have the property `P`. -/
def Tree.All (P : ℕ → ℕ → Prop) : Tree → Prop
  | .nil => True
  | .leaf p n => P p n
  | .node l r => l.All P ∧ r.All P

/-- Look up the clause with number `i`. -/
def Tree.get : Tree → ℕ → (ℕ → ℕ → Bool) → Bool
  | .nil, _, _ => false
  | .leaf p n, _, k => k p n
  | .node l r, i, k => bif Nat.beq (Nat.mod i 2) 0 then l.get (Nat.div i 2) k
      else r.get (Nat.div i 2) k

theorem Tree.get_sound {P : ℕ → ℕ → Prop} {t : Tree} {i : ℕ} {k : ℕ → ℕ → Bool} (h : t.All P)
    (hk : t.get i k = true) : ∃ p n, P p n ∧ k p n = true := by
  induction t generalizing i with
  | nil => simp [get] at hk
  | leaf p n => exact ⟨p, n, h, hk⟩
  | node l r hl hr =>
    rw [get] at hk
    cases hc : Nat.beq (Nat.mod i 2) 0 <;> rw [hc] at hk
    · exact hr h.2 hk
    · exact hl h.1 hk

/-- Store a clause under the number `i`; the first argument is the depth of the tree. -/
def Tree.insert : ℕ → Tree → ℕ → ℕ → ℕ → (Tree → Bool) → Bool
  | 0, _, _, p, n, k => k (.leaf p n)
  | d + 1, .node l r, i, p, n, k => bif Nat.beq (Nat.mod i 2) 0
      then insert d l (Nat.div i 2) p n fun l' => k (.node l' r)
      else insert d r (Nat.div i 2) p n fun r' => k (.node l r')
  | d + 1, _, i, p, n, k => bif Nat.beq (Nat.mod i 2) 0
      then insert d .nil (Nat.div i 2) p n fun l' => k (.node l' .nil)
      else insert d .nil (Nat.div i 2) p n fun r' => k (.node .nil r')

theorem Tree.insert_sound {P : ℕ → ℕ → Prop} {p n : ℕ} (hpn : P p n) :
    ∀ {d : ℕ} {t : Tree} {i : ℕ} {k : Tree → Bool}, t.All P → insert d t i p n k = true →
      ∃ t', t'.All P ∧ k t' = true
  | 0, _, _, _, _, hk => ⟨.leaf p n, hpn, by simpa [insert] using hk⟩
  | d + 1, .node l r, i, k, h, hk => by
    rw [insert] at hk
    cases hc : Nat.beq (Nat.mod i 2) 0 <;> rw [hc] at hk
    · obtain ⟨t', h1, h2⟩ := insert_sound hpn h.2 hk
      exact ⟨.node l t', ⟨h.1, h1⟩, h2⟩
    · obtain ⟨t', h1, h2⟩ := insert_sound hpn h.1 hk
      exact ⟨.node t' r, ⟨h1, h.2⟩, h2⟩
  | d + 1, .nil, i, k, h, hk => by
    rw [insert] at hk
    · cases hc : Nat.beq (Nat.mod i 2) 0 <;> rw [hc] at hk
      · obtain ⟨t', h1, h2⟩ := insert_sound (t := .nil) hpn trivial hk
        exact ⟨.node .nil t', ⟨trivial, h1⟩, h2⟩
      · obtain ⟨t', h1, h2⟩ := insert_sound (t := .nil) hpn trivial hk
        exact ⟨.node t' .nil, ⟨h1, trivial⟩, h2⟩
    · rintro _ _ ⟨⟩
  | d + 1, .leaf p' n', i, k, h, hk => by
    rw [insert] at hk
    · cases hc : Nat.beq (Nat.mod i 2) 0 <;> rw [hc] at hk
      · obtain ⟨t', h1, h2⟩ := insert_sound (t := .nil) hpn trivial hk
        exact ⟨.node .nil t', ⟨trivial, h1⟩, h2⟩
      · obtain ⟨t', h1, h2⟩ := insert_sound (t := .nil) hpn trivial hk
        exact ⟨.node t' .nil, ⟨h1, trivial⟩, h2⟩
    · rintro _ _ ⟨⟩

/-! ### The checker -/

/-- Evaluate `x` before going on. -/
def force (x : ℕ) (k : ℕ → Bool) : Bool :=
  match x with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem force_eq (x : ℕ) (k : ℕ → Bool) : force x k = k x := by cases x <;> rfl

/-- Resolve the clause `p`, `n` with the clause `p'`, `n'`. The set of variables with opposite signs is `m`; it has to
consist of one variable. -/
def resolve (p n p' n' m : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  bif Nat.beq m (Nat.shiftLeft 1 (Nat.log2 m)) then
    force (Nat.xor (Nat.lor p p')
      (Nat.xor (Nat.shiftLeft m 32) (Nat.mod (Nat.add p (Nat.mul 5 p')) 4294967296))) fun a =>
    force (Nat.xor (Nat.lor n n')
      (Nat.xor (Nat.shiftLeft m 32) (Nat.mod (Nat.add n (Nat.mul 5 n')) 4294967296))) fun b => k a b
  else false

theorem resolve_sound {v : ℕ → Prop} {p n p' n' : ℕ} {k : ℕ → ℕ → Bool} (h : Sat v p n) (h' : Sat v p' n')
    (hk : resolve p n p' n' (Nat.shiftRight (Nat.lor (Nat.land p n') (Nat.land n p')) 32) k = true) :
    ∃ a b, Sat v a b ∧ k a b = true := by
  unfold resolve at hk
  simp only [force_eq] at hk
  cases hc : Nat.beq (Nat.shiftRight (Nat.lor (Nat.land p n') (Nat.land n p')) 32)
      (Nat.shiftLeft 1 (Nat.log2 (Nat.shiftRight (Nat.lor (Nat.land p n') (Nat.land n p')) 32))) <;>
    rw [hc] at hk
  · simp at hk
  · exact ⟨_, _, h.resolve _ _ h' rfl (Nat.eq_of_beq_eq_true hc), hk⟩

/-- Resolve the clause `p`, `n` with the clauses whose numbers are in the list. -/
def chain (t : Tree) : List ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | [], p, n, k => k p n
  | i :: l, p, n, k => t.get i fun p' n' =>
      resolve p n p' n' (Nat.shiftRight (Nat.lor (Nat.land p n') (Nat.land n p')) 32) fun a b =>
        chain t l a b k

theorem chain_sound {v : ℕ → Prop} {t : Tree} (ht : t.All (Sat v)) {l : List ℕ} {p n : ℕ}
    {k : ℕ → ℕ → Bool} (h : Sat v p n) (hk : chain t l p n k = true) :
    ∃ p' n', Sat v p' n' ∧ k p' n' = true := by
  induction l generalizing p n with
  | nil => exact ⟨p, n, h, hk⟩
  | cons i l ih =>
    rw [chain] at hk
    obtain ⟨p', n', h1, h2⟩ := Tree.get_sound ht hk
    obtain ⟨a, b, h3, h4⟩ := resolve_sound h h1 h2
    exact ih h3 h4

/-- Carry out all steps. The result is `true` if the empty clause is reached. -/
def steps : List (List ℕ) → ℕ → Tree → Bool
  | [], _, _ => false
  | [] :: _, _, _ => false
  | (i :: l) :: s, j, t => t.get i fun p n => chain t l p n fun a b =>
      bif Nat.beq (Nat.shiftRight a 32) 0 && Nat.beq (Nat.shiftRight b 32) 0 then true
      else t.insert 12 j a b fun t' => steps s (j + 1) t'

theorem steps_sound {v : ℕ → Prop} {s : List (List ℕ)} {j : ℕ} {t : Tree} (ht : t.All (Sat v)) :
    steps s j t ≠ true := by
  induction s generalizing j t with
  | nil => simp [steps]
  | cons c s ih =>
    cases c with
    | nil => simp [steps]
    | cons i l =>
      intro hk
      rw [steps] at hk
      obtain ⟨p, n, h1, h2⟩ := Tree.get_sound ht hk
      obtain ⟨a, b, h3, h4⟩ := chain_sound ht h1 h2
      cases hc : (Nat.beq (Nat.shiftRight a 32) 0 && Nat.beq (Nat.shiftRight b 32) 0) <;> rw [hc] at h4
      · obtain ⟨t', h5, h6⟩ := Tree.insert_sound h3 ht h4
        exact ih h5 h6
      · rw [Bool.and_eq_true] at hc
        exact not_sat_empty v (Nat.eq_of_beq_eq_true hc.1) (Nat.eq_of_beq_eq_true hc.2) h3

/-- The numbers which describe a clause that is given as a list of literals. -/
def pack : List (ℕ × Bool) → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | [], p, n, k => k p n
  | (i, b) :: l, p, n, k => bif b then force (Nat.lor p (Nat.shiftLeft 4294967296 i)) fun p' => pack l p' n k
      else force (Nat.lor n (Nat.shiftLeft 4294967296 i)) fun n' => pack l p n' k

theorem pack_sound {l : List (ℕ × Bool)} {p n : ℕ} {k : ℕ → ℕ → Bool} (h : pack l p n k = true) :
    ∃ p' n', k p' n' = true ∧ (∀ i, p.testBit i = true → p'.testBit i = true) ∧
      (∀ i, n.testBit i = true → n'.testBit i = true) ∧
      ∀ x ∈ l, if x.2 = true then p'.testBit (x.1 + 32) = true else n'.testBit (x.1 + 32) = true := by
  induction l generalizing p n with
  | nil => exact ⟨p, n, h, fun _ h => h, fun _ h => h, by simp⟩
  | cons x l ih =>
    obtain ⟨i, b⟩ := x
    have key : ∀ m : ℕ, (Nat.lor m (Nat.shiftLeft 4294967296 i)) = m ||| 2 ^ (i + 32) := fun m => by
      have h1 : Nat.shiftLeft 4294967296 i = 2 ^ (i + 32) := by
        rw [show Nat.shiftLeft 4294967296 i = 4294967296 <<< i from rfl, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm]
      rw [h1]
      rfl
    cases b
    · simp only [pack, Bool.cond_false, force_eq, key] at h
      obtain ⟨p', n', h1, h2, h3, h4⟩ := ih h
      refine ⟨p', n', h1, h2, fun j hj => h3 j (by simp [hj]), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa using h3 (i + 32) (by simp)
      · exact h4 x hx
    · simp only [pack, Bool.cond_true, force_eq, key] at h
      obtain ⟨p', n', h1, h2, h3, h4⟩ := ih h
      refine ⟨p', n', h1, fun j hj => h2 j (by simp [hj]), h3, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa using h2 (i + 32) (by simp)
      · exact h4 x hx

/-- Store the clauses with the given descriptions. Empty clauses and clauses which contain a literal
and its negation are rejected. -/
def load (lits : ℕ → List (ℕ × Bool)) : List ℕ → ℕ → Tree → (ℕ → Tree → Bool) → Bool
  | [], j, t, k => k j t
  | c :: l, j, t, k => bif (lits c).isEmpty then false else pack (lits c) c c fun p n =>
      bif Nat.beq (Nat.shiftRight (Nat.land p n) 32) 0 then t.insert 12 j p n fun t' => load lits l (j + 1) t' k
      else false

theorem load_sound {v : ℕ → Prop} {lits : ℕ → List (ℕ × Bool)}
    (hv : ∀ c, lits c ≠ [] → ∃ x ∈ lits c, (v x.1 ↔ x.2 = true)) {l : List ℕ} {j : ℕ} {t : Tree}
    {k : ℕ → Tree → Bool} (ht : t.All (Sat v)) (h : load lits l j t k = true) :
    ∃ j' t', t'.All (Sat v) ∧ k j' t' = true := by
  induction l generalizing j t with
  | nil => exact ⟨j, t, ht, h⟩
  | cons c l ih =>
    rw [load] at h
    have hne : lits c ≠ [] := by
      intro h0
      rw [h0] at h
      simp at h
    have he : (lits c).isEmpty = false := by simpa using hne
    rw [he, Bool.cond_false] at h
    obtain ⟨p, n, h1, -, -, h2⟩ := pack_sound h
    cases hc : Nat.beq (Nat.shiftRight (Nat.land p n) 32) 0 <;> rw [hc] at h1
    · simp at h1
    · have h0 : (p &&& n) >>> 32 = 0 := Nat.eq_of_beq_eq_true hc
      have hs : Sat v p n := by
        obtain ⟨⟨i, b⟩, h3, h4⟩ := hv c hne
        have h5 := h2 _ h3
        have h6 : (p.testBit (i + 32) && n.testBit (i + 32)) = false := by
          rw [← Nat.testBit_and, testBit_of_shiftRight h0]
        refine ⟨i, ?_⟩
        cases b
        · right; simp_all
        · left; simp_all
      obtain ⟨t', h3, h4⟩ := Tree.insert_sound hs ht h1
      exact ih h3 h4

/-- The complete check. -/
def run (lits : ℕ → List (ℕ × Bool)) (clauses : List ℕ) (s : List (List ℕ)) : Bool :=
  load lits clauses 0 .nil fun j t => steps s j t

/-- If the check succeeds, then no assignment satisfies all clauses. -/
theorem run_sound {lits : ℕ → List (ℕ × Bool)} {clauses : List ℕ} {s : List (List ℕ)}
    (h : run lits clauses s = true) (v : ℕ → Prop) :
    ¬ ∀ c, lits c ≠ [] → ∃ x ∈ lits c, (v x.1 ↔ x.2 = true) := by
  intro hv
  obtain ⟨j, t, h1, h2⟩ := load_sound hv (t := .nil) trivial h
  exact steps_sound h1 h2

end Lax363997Proofs.Resolution
