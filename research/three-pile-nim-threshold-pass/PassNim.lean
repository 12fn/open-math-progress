/-
Three-pile Nim with a one-time pass that is allowed only while the total number of
stones is at least `m`  (Miyadera, Manabe, "Restricted Nim with a Pass",
Integers 23 (2023) #G3, Definition 4.1).  We prove Conjecture 1 of that paper:
for `m = 4k` the P-positions are exactly

  {(x,y,z,0) : x ⊕ y ⊕ z = 0} ∪ {(x,y,z,1) : x+y+z < m, x ⊕ y ⊕ z = 0}
                              ∪ {(x,y,z,1) : x+y+z ≥ m, x ⊕ y ⊕ z = 1}.
-/
import Mathlib

namespace PassNim

/-! ## Outcome classes of an arbitrary impartial game (normal play) -/

section Outcome
variable {α : Type*} (move : α → α → Prop)

mutual
  /-- `IsP move p`: the previous player wins from `p` (normal play): every move from `p`
  leads to an N-position.  In particular a position with no moves is a P-position. -/
  inductive IsP : α → Prop
    | intro (p : α) : (∀ q, move p q → IsN q) → IsP p
  /-- `IsN move p`: the next player wins from `p`: some move leads to a P-position. -/
  inductive IsN : α → Prop
    | intro (p q : α) : move p q → IsP q → IsN p
end

variable {move}

/-- If every play terminates, no position is both P and N. -/
theorem not_isP_and_isN (wf : WellFounded (fun q p => move p q)) (p : α) :
    ¬ (IsP move p ∧ IsN move p) := by
  induction p using wf.induction with
  | _ p ih =>
    rintro ⟨hP, hN⟩
    cases hP with
    | intro _ hall =>
      cases hN with
      | intro _ q hq hPq => exact ih q hq ⟨hPq, hall q hq⟩

/-- The standard characterisation: if every play terminates and a set `S` of positions
satisfies (A) no move goes from `S` to `S` and (B) every position outside `S` has a move
into `S`, then `S` is the set of P-positions and its complement the set of N-positions. -/
theorem outcome_of_kernel (wf : WellFounded (fun q p => move p q)) (S : α → Prop)
    (hA : ∀ p q, S p → move p q → ¬ S q)
    (hB : ∀ p, ¬ S p → ∃ q, move p q ∧ S q) (p : α) :
    (IsP move p ↔ S p) ∧ (IsN move p ↔ ¬ S p) := by
  have key : ∀ p, (S p → IsP move p) ∧ (¬ S p → IsN move p) := by
    intro p
    induction p using wf.induction with
    | _ p ih =>
      refine ⟨fun hS => IsP.intro p (fun q hq => (ih q hq).2 (hA p q hS hq)), fun hS => ?_⟩
      obtain ⟨q, hq, hSq⟩ := hB p hS
      exact IsN.intro p q hq ((ih q hq).1 hSq)
  refine ⟨⟨fun hP => ?_, (key p).1⟩, ⟨fun hN hS => ?_, (key p).2⟩⟩
  · by_contra hS
    exact not_isP_and_isN wf p ⟨hP, (key p).2 hS⟩
  · exact not_isP_and_isN wf p ⟨(key p).1 hS, hN⟩

end Outcome

/-! ## The game of Definition 4.1 -/

/-- A position `(x, y, z, p)`: three piles and the flag `pass` (`true` = the pass-move is
still available, the paper's `p = 1`). -/
structure Pos where
  x : ℕ
  y : ℕ
  z : ℕ
  pass : Bool

/-- Total number of stones. -/
def Pos.total (p : Pos) : ℕ := p.x + p.y + p.z

/-- Nim-sum of the three piles. -/
def Pos.nimsum (p : Pos) : ℕ := p.x ^^^ p.y ^^^ p.z

/-- The moves of the game with threshold `m`: remove at least one stone from one pile
(the pass flag is unchanged), or, if the pass is still available and the total number of
stones is at least `m`, pass (the piles are unchanged and the pass is no longer available). -/
inductive Move (m : ℕ) : Pos → Pos → Prop
  | take1 (x y z : ℕ) (b : Bool) (x' : ℕ) : x' < x → Move m ⟨x, y, z, b⟩ ⟨x', y, z, b⟩
  | take2 (x y z : ℕ) (b : Bool) (y' : ℕ) : y' < y → Move m ⟨x, y, z, b⟩ ⟨x, y', z, b⟩
  | take3 (x y z : ℕ) (b : Bool) (z' : ℕ) : z' < z → Move m ⟨x, y, z, b⟩ ⟨x, y, z', b⟩
  | pass (x y z : ℕ) : m ≤ x + y + z → Move m ⟨x, y, z, true⟩ ⟨x, y, z, false⟩

/-- The conjectured set of P-positions (Conjecture 1), written as the union in the paper. -/
def ConjP (m : ℕ) (p : Pos) : Prop :=
  (p.pass = false ∧ p.nimsum = 0) ∨
  (p.pass = true ∧ p.total < m ∧ p.nimsum = 0) ∨
  (p.pass = true ∧ m ≤ p.total ∧ p.nimsum = 1)

/-! ## Termination -/

theorem move_wf (m : ℕ) : WellFounded (fun q p : Pos => Move m p q) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun p : Pos => p.total + (if p.pass then 1 else 0)))
    ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
  intro q p h
  cases h <;> simp [InvImage, Pos.total] <;> omega

/-! ## Arithmetic of nim-sums -/

/-- The nim-sum that a P-position must have: `1` if the pass can be used now, else `0`. -/
def target (m : ℕ) (b : Bool) (tot : ℕ) : ℕ := if b = true ∧ m ≤ tot then 1 else 0

theorem conjP_iff (m : ℕ) (p : Pos) : ConjP m p ↔ p.nimsum = target m p.pass p.total := by
  unfold ConjP target
  cases hb : p.pass <;> by_cases h : m ≤ p.total <;> simp [h]; omega

theorem ns_mod (a b c : ℕ) : (a ^^^ b ^^^ c) % 2 = (a + b + c) % 2 := by
  have h1 := @Nat.xor_mod_two_eq (a ^^^ b) c
  have h2 := @Nat.xor_mod_two_eq a b
  omega

theorem ns_div (a b c : ℕ) : (a ^^^ b ^^^ c) / 2 = a / 2 ^^^ b / 2 ^^^ c / 2 := by
  rw [Nat.xor_div_two, Nat.xor_div_two]

theorem ns_div_mod (a b c : ℕ) :
    ((a ^^^ b ^^^ c) / 2) % 2 = (a / 2 + b / 2 + c / 2) % 2 := by
  rw [ns_div, ns_mod]

theorem xor_one_div (w : ℕ) : (w ^^^ 1) / 2 = w / 2 := by
  rw [Nat.xor_div_two]; simp

theorem xor_one_mod (w : ℕ) : (w ^^^ 1) % 2 = (w + 1) % 2 := Nat.xor_mod_two_eq

theorem ns_cancel {a a' b c : ℕ} (h : a ^^^ b ^^^ c = a' ^^^ b ^^^ c) : a = a' :=
  Nat.xor_left_inj.1 (Nat.xor_left_inj.1 h)

theorem ns_fill (b c t : ℕ) : (b ^^^ c ^^^ t) ^^^ b ^^^ c = t := by
  have e : (b ^^^ c ^^^ t) ^^^ b ^^^ c = t ^^^ ((b ^^^ c) ^^^ (b ^^^ c)) := by
    simp only [Nat.xor_comm, Nat.xor_left_comm]
  rw [e, Nat.xor_self, Nat.xor_zero]

theorem ns_swap12 (a b c : ℕ) : a ^^^ b ^^^ c = b ^^^ a ^^^ c := by
  rw [Nat.xor_comm a b]

theorem ns_swap13 (a b c : ℕ) : a ^^^ b ^^^ c = c ^^^ b ^^^ a := by
  simp only [Nat.xor_comm, Nat.xor_left_comm]

/-- (A) for a Nim move: lowering the first pile never leads from the conjectured P-set into
itself.  This uses only that the threshold is even. -/
theorem take_out (k : ℕ) (f : Bool) {a a' b c : ℕ} (hlt : a' < a)
    (h : a ^^^ b ^^^ c = target (4 * k) f (a + b + c)) :
    a' ^^^ b ^^^ c ≠ target (4 * k) f (a' + b + c) := by
  intro h'
  have hne : a ^^^ b ^^^ c ≠ a' ^^^ b ^^^ c := fun e => by
    have := ns_cancel e; omega
  have m1 := ns_mod a b c
  have m2 := ns_mod a' b c
  have d1 := ns_div a b c
  have d2 := ns_div a' b c
  unfold target at h h'
  split_ifs at h h' with c1 c2 c2
  · exact hne (h.trans h'.symm)
  · -- nim-sum 1 with the pass available, moved to nim-sum 0 below the threshold
    rw [h] at d1 m1; rw [h'] at d2 m2
    have e : a / 2 = a' / 2 := by
      have : a / 2 ^^^ b / 2 ^^^ c / 2 = a' / 2 ^^^ b / 2 ^^^ c / 2 := by rw [← d1, ← d2]
      exact ns_cancel this
    have hf := c1.1
    have : ¬ (4 * k ≤ a' + b + c) := fun hh => c2 ⟨hf, hh⟩
    omega
  · exact c1 ⟨c2.1, by omega⟩
  · exact hne (h.trans h'.symm)

/-- The winning Nim move in the first pile when the pass is available, the total is at least
`4k`, and the first pile carries the leading bit of the nim-sum (which is at least 2).
This is the step that uses three piles and `4 ∣ m`. -/
theorem take_in_pass (k : ℕ) {a b c : ℕ} (hlt : b / 2 ^^^ c / 2 < a / 2) :
    ∃ a', a' < a ∧ a' ^^^ b ^^^ c = target (4 * k) true (a' + b + c) := by
  have hw : (b ^^^ c) / 2 = b / 2 ^^^ c / 2 := Nat.xor_div_two
  have hd := xor_one_div (b ^^^ c)
  have hm := xor_one_mod (b ^^^ c)
  by_cases hT : 4 * k ≤ (b ^^^ c ^^^ 1) + b + c
  · refine ⟨b ^^^ c ^^^ 1, by omega, ?_⟩
    rw [ns_fill]; simp [target, hT]
  · refine ⟨b ^^^ c, by omega, ?_⟩
    have h0 : (b ^^^ c) ^^^ b ^^^ c = 0 := by
      have := ns_fill b c 0; rwa [Nat.xor_zero] at this
    have m1 := ns_mod (b ^^^ c) b c
    have m2 := ns_div_mod (b ^^^ c) b c
    rw [h0] at m1 m2
    have hlt' : ¬ (4 * k ≤ (b ^^^ c) + b + c) := by omega
    rw [h0]; simp [target, hlt']

/-- (B): every position outside the conjectured P-set has a move into it. -/
theorem exists_good (k : ℕ) (f : Bool) (a b c : ℕ)
    (h : a ^^^ b ^^^ c ≠ target (4 * k) f (a + b + c)) :
    (∃ a', a' < a ∧ a' ^^^ b ^^^ c = target (4 * k) f (a' + b + c)) ∨
    (∃ b', b' < b ∧ a ^^^ b' ^^^ c = target (4 * k) f (a + b' + c)) ∨
    (∃ c', c' < c ∧ a ^^^ b ^^^ c' = target (4 * k) f (a + b + c')) ∨
    (f = true ∧ 4 * k ≤ a + b + c ∧ a ^^^ b ^^^ c = 0) := by
  by_cases hc : f = true ∧ 4 * k ≤ a + b + c
  · obtain ⟨rfl, hT⟩ := hc
    have ht : target (4 * k) true (a + b + c) = 1 := by simp [target, hT]
    rw [ht] at h
    by_cases h0 : a ^^^ b ^^^ c = 0
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hT, h0⟩))
    · have hd := ns_div a b c
      have hne : a / 2 ^^^ b / 2 ^^^ c / 2 ≠ 0 := by rw [← hd]; omega
      rcases Nat.xor_trichotomy hne with h1 | h1 | h1
      · exact Or.inl (take_in_pass k h1)
      · obtain ⟨b', hb, e⟩ := take_in_pass k (a := b) (b := c) (c := a) h1
        refine Or.inr (Or.inl ⟨b', hb, ?_⟩)
        have e1 : a ^^^ b' ^^^ c = b' ^^^ c ^^^ a := by
          simp only [Nat.xor_comm, Nat.xor_left_comm]
        have e2 : a + b' + c = b' + c + a := by omega
        rw [e1, e2]; exact e
      · obtain ⟨c', hc', e⟩ := take_in_pass k (a := c) (b := a) (c := b) h1
        refine Or.inr (Or.inr (Or.inl ⟨c', hc', ?_⟩))
        have e1 : a ^^^ b ^^^ c' = c' ^^^ a ^^^ b := by
          simp only [Nat.xor_comm, Nat.xor_left_comm]
        have e2 : a + b + c' = c' + a + b := by omega
        rw [e1, e2]; exact e
  · -- ordinary Nim: the pass is gone or the total is below the threshold
    have ht : ∀ t, t ≤ a + b + c → target (4 * k) f t = 0 := by
      intro t htl
      have : ¬ (f = true ∧ 4 * k ≤ t) := fun hh => hc ⟨hh.1, by omega⟩
      simp [target, this]
    rw [ht _ le_rfl] at h
    rcases Nat.xor_trichotomy h with h1 | h1 | h1
    · refine Or.inl ⟨b ^^^ c, h1, ?_⟩
      rw [ht _ (by omega)]
      have := ns_fill b c 0; rwa [Nat.xor_zero] at this
    · refine Or.inr (Or.inl ⟨c ^^^ a, h1, ?_⟩)
      rw [ht _ (by omega)]
      have e1 : a ^^^ (c ^^^ a) ^^^ c = (c ^^^ a) ^^^ (c ^^^ a) := by
        simp only [Nat.xor_comm, Nat.xor_left_comm]
      rw [e1, Nat.xor_self]
    · refine Or.inr (Or.inr (Or.inl ⟨a ^^^ b, h1, ?_⟩))
      rw [ht _ (by omega)]
      exact Nat.xor_self _

/-! ## Conjecture 1 -/

theorem conjP_closed (k : ℕ) (p q : Pos) (hp : ConjP (4 * k) p) (hm : Move (4 * k) p q) :
    ¬ ConjP (4 * k) q := by
  rw [conjP_iff] at hp ⊢
  cases hm with
  | take1 x y z b x' hlt => exact take_out k b hlt hp
  | take2 x y z b y' hlt =>
    simp only [Pos.nimsum, Pos.total] at hp ⊢
    have e1 : x + y + z = y + x + z := by omega
    have e2 : x + y' + z = y' + x + z := by omega
    rw [ns_swap12, e1] at hp
    rw [ns_swap12, e2]
    exact take_out k b hlt hp
  | take3 x y z b z' hlt =>
    simp only [Pos.nimsum, Pos.total] at hp ⊢
    have e1 : x + y + z = z + y + x := by omega
    have e2 : x + y + z' = z' + y + x := by omega
    rw [ns_swap13, e1] at hp
    rw [ns_swap13, e2]
    exact take_out k b hlt hp
  | pass x y z hT =>
    simp only [Pos.nimsum, Pos.total, target] at hp ⊢
    simp [hT] at hp
    simp [hp]

theorem conjP_reach (k : ℕ) (p : Pos) (hp : ¬ ConjP (4 * k) p) :
    ∃ q, Move (4 * k) p q ∧ ConjP (4 * k) q := by
  rw [conjP_iff] at hp
  obtain ⟨x, y, z, b⟩ := p
  rcases exists_good k b x y z hp with ⟨x', hlt, e⟩ | ⟨y', hlt, e⟩ | ⟨z', hlt, e⟩ | ⟨rfl, hT, e⟩
  · exact ⟨⟨x', y, z, b⟩, Move.take1 x y z b x' hlt, (conjP_iff _ _).2 e⟩
  · exact ⟨⟨x, y', z, b⟩, Move.take2 x y z b y' hlt, (conjP_iff _ _).2 e⟩
  · exact ⟨⟨x, y, z', b⟩, Move.take3 x y z b z' hlt, (conjP_iff _ _).2 e⟩
  · exact ⟨⟨x, y, z, false⟩, Move.pass x y z hT, Or.inl ⟨rfl, e⟩⟩

/-- **Conjecture 1 of Miyadera–Manabe (Integers 23 (2023) #G3).**  In three-pile Nim with a
one-time pass that is allowed only while the total is at least `m = 4k`, the P-positions
are exactly the positions in the conjectured set, and all other positions are N-positions. -/
theorem conjecture1 (k : ℕ) (p : Pos) :
    (IsP (Move (4 * k)) p ↔ ConjP (4 * k) p) ∧ (IsN (Move (4 * k)) p ↔ ¬ ConjP (4 * k) p) :=
  outcome_of_kernel (move_wf (4 * k)) (ConjP (4 * k)) (conjP_closed k) (conjP_reach k) p

/-- The statement in the paper's form, with explicit coordinates. -/
theorem conjecture1' (k x y z : ℕ) (pass : Bool) :
    IsP (Move (4 * k)) ⟨x, y, z, pass⟩ ↔
      (pass = false ∧ x ^^^ y ^^^ z = 0) ∨
      (pass = true ∧ x + y + z < 4 * k ∧ x ^^^ y ^^^ z = 0) ∨
      (pass = true ∧ 4 * k ≤ x + y + z ∧ x ^^^ y ^^^ z = 1) :=
  (conjecture1 k ⟨x, y, z, pass⟩).1

/-! ## Sanity checks of the definitions -/

/-- The terminal position is a P-position (normal play) when `m ≥ 1`. -/
example (m : ℕ) (hm : 1 ≤ m) (b : Bool) : IsP (Move m) ⟨0, 0, 0, b⟩ := by
  refine IsP.intro _ (fun q hq => ?_)
  cases hq <;> omega

/-- For `m = 3` the formula fails: `(1,1,1)` with the pass available has nim-sum 1 and total
`≥ 3` but is an N-position (remove a whole pile). -/
example : IsN (Move 3) ⟨1, 1, 1, true⟩ := by
  refine IsN.intro _ ⟨0, 1, 1, true⟩ (Move.take1 1 1 1 true 0 (by omega)) ?_
  refine IsP.intro _ (fun q hq => ?_)
  cases hq with
  | take1 _ _ _ _ x' h => omega
  | take2 _ _ _ _ y' h =>
    obtain rfl : y' = 0 := by omega
    exact IsN.intro _ ⟨0, 0, 0, true⟩ (Move.take3 0 0 1 true 0 (by omega))
      (IsP.intro _ (fun q hq => by cases hq <;> omega))
  | take3 _ _ _ _ z' h =>
    obtain rfl : z' = 0 := by omega
    exact IsN.intro _ ⟨0, 0, 0, true⟩ (Move.take2 0 1 0 true 0 (by omega))
      (IsP.intro _ (fun q hq => by cases hq <;> omega))
  | pass _ _ _ h => omega

end PassNim

#print axioms PassNim.conjecture1
#print axioms PassNim.conjecture1'
#print axioms PassNim.outcome_of_kernel
