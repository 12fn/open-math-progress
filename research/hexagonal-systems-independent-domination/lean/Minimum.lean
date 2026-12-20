import Graphs

namespace Hex
open Finset
variable {n : Nat}

/-- x indicates selection at v, y selection of at least one of its neighbors. -/
def ok (i x y : Bool) : Prop :=
  ((x || y) && !(i && x && y)) = true

instance (i x y : Bool) : Decidable (ok i x y) := by unfold ok; infer_instance

def valid (G : Graph n) (i : Bool) (f : Fin n → Bool) : Prop :=
  ∀ v, ok i (f v) ((G v).any f)

def weight (f : Fin n → Bool) := (univ.filter fun v => f v = true).card

def exactNumber (G : Graph n) (i : Bool) (k : Nat) : Prop :=
  (∃ f, valid G i f ∧ weight f = k) ∧ (∀ f, valid G i f → k ≤ weight f)

theorem interpretation (G : Graph n) (i : Bool) (f : Fin n → Bool) :
    valid G i f ↔
    (∀ v, f v = true ∨ ∃ w ∈ G v, f w = true) ∧
    (i = true → ∀ v, f v = true → ∀ w ∈ G v, f w = false) := by
  simp only [valid, ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, Bool.and_eq_false_iff, List.any_eq_false]
  cases i <;> simp; grind

private theorem countList (l : List (Fin n)) (f : Fin n → Bool) :
    (l.filter f).length = (l.map (fun x => (f x).toNat)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih, Nat.add_comm]

theorem weightEq (f : Fin n → Bool) :
    weight f = ((List.finRange n).map (fun x => (f x).toNat)).sum := by
  rw [← countList, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange n).filter f)]
  unfold weight
  congr 1
  ext v
  simp

-- Potential at a separator. x,y are the two selection bits and p,q are
-- the bits at their previous neighbors, on the completed side.
def potential (uu uc cu cc sx sy xy : Nat) (x y p q : Bool) : Nat :=
  if x then (if y then xy else sx)
  else if y then sy
  else if p then (if q then cc else cu)
  else if q then uc else uu

def P1 (_i : Bool) := potential 10 10 10 10 10 (if _i then 10 else 9) 9
def P2 (i : Bool) := potential 9 9 9 9 8 (if i then 9 else 8) 8
def P3 (i : Bool) := potential 9 8 8 (if i then 8 else 7) 7 7 7
def P4 (i : Bool) := potential 7 7 7 7 6 6 (if i then 8 else 5)
def P5 (_i : Bool) := potential 5 5 5 5 5 5 5
def P6 (_i : Bool) := potential 5 4 5 4 3 4 3
def P7 (_i : Bool) := potential 3 3 3 3 3 2 2
def P8 (_i : Bool) := potential 2 2 2 2 1 1 1

def target (i : Bool) : Nat := if i then 12 else 11


private theorem splice {a b c d : Nat} (h : a ≤ b + c) (k : c ≤ d) : a ≤ b + d :=
  h.trans (Nat.add_le_add_left k _)


-- Local certificates

theorem cell0 : ∀ (i x0 x1 x2 x3 x4 x5 : Bool),
    ok i x0 (x1 || (x2 || false)) →
    ok i x1 (x0 || (x5 || false)) →
    ok i x2 (x0 || (x3 || false)) →
    ok i x5 (x1 || (x4 || false)) →
    target i ≤ x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat + P1 i x3 x4 x2 x5 := by
  decide +kernel

theorem cell1 : ∀ (i x2 x3 x4 x5 x6 x7 x8 x9 : Bool),
    ok i x3 (x2 || (x4 || (x6 || false))) →
    ok i x4 (x3 || (x5 || (x9 || false))) →
    ok i x8 (x7 || (x9 || false)) →
    ok i x9 (x4 || (x8 || false)) →
    P1 i x3 x4 x2 x5 ≤ x6.toNat + x7.toNat + x8.toNat + x9.toNat + P2 i x6 x7 x3 x8 := by
  decide +kernel

theorem cell2 : ∀ (i x3 x6 x7 x8 x10 x11 x12 x13 : Bool),
    ok i x6 (x3 || (x7 || (x10 || false))) →
    ok i x7 (x6 || (x8 || (x13 || false))) →
    ok i x10 (x6 || (x11 || false)) →
    ok i x11 (x10 || (x12 || false)) →
    P2 i x6 x7 x3 x8 ≤ x10.toNat + x11.toNat + x12.toNat + x13.toNat + P3 i x12 x13 x11 x7 := by
  decide +kernel

theorem cell3 : ∀ (i x7 x11 x12 x13 x14 x15 x16 x17 : Bool),
    ok i x12 (x11 || (x13 || (x14 || false))) →
    ok i x13 (x7 || (x12 || (x17 || false))) →
    ok i x14 (x12 || (x15 || false)) →
    ok i x17 (x13 || (x16 || false)) →
    P3 i x12 x13 x11 x7 ≤ x14.toNat + x15.toNat + x16.toNat + x17.toNat + P4 i x15 x16 x14 x17 := by
  decide +kernel

theorem cell4 : ∀ (i x14 x15 x16 x17 x18 x19 x20 x21 : Bool),
    ok i x15 (x14 || (x16 || (x18 || false))) →
    ok i x16 (x15 || (x17 || (x21 || false))) →
    ok i x18 (x15 || (x19 || false)) →
    ok i x21 (x16 || (x20 || false)) →
    P4 i x15 x16 x14 x17 ≤ x18.toNat + x19.toNat + x20.toNat + x21.toNat + P5 i x19 x20 x18 x21 := by
  decide +kernel

theorem cell5 : ∀ (i x18 x19 x20 x21 x22 x23 x24 x25 : Bool),
    ok i x19 (x18 || (x20 || (x22 || false))) →
    ok i x20 (x19 || (x21 || (x25 || false))) →
    ok i x24 (x23 || (x25 || false)) →
    ok i x25 (x20 || (x24 || false)) →
    P5 i x19 x20 x18 x21 ≤ x22.toNat + x23.toNat + x24.toNat + x25.toNat + P6 i x22 x23 x19 x24 := by
  decide +kernel

theorem cell6 : ∀ (i x19 x22 x23 x24 x26 x27 x28 x29 : Bool),
    ok i x22 (x19 || (x23 || (x26 || false))) →
    ok i x23 (x22 || (x24 || (x29 || false))) →
    ok i x26 (x22 || (x27 || false)) →
    ok i x29 (x23 || (x28 || false)) →
    P6 i x22 x23 x19 x24 ≤ x26.toNat + x27.toNat + x28.toNat + x29.toNat + P7 i x27 x28 x26 x29 := by
  decide +kernel

theorem cell7 : ∀ (i x26 x27 x28 x29 x30 x31 x32 x33 : Bool),
    ok i x27 (x26 || (x28 || (x30 || false))) →
    ok i x28 (x27 || (x29 || (x33 || false))) →
    ok i x32 (x31 || (x33 || false)) →
    ok i x33 (x28 || (x32 || false)) →
    P7 i x27 x28 x26 x29 ≤ x30.toNat + x31.toNat + x32.toNat + x33.toNat + P8 i x30 x31 x27 x32 := by
  decide +kernel

theorem cell8 : ∀ (i x27 x30 x31 x32 x34 x35 x36 x37 : Bool),
    ok i x30 (x27 || (x31 || (x34 || false))) →
    ok i x31 (x30 || (x32 || (x37 || false))) →
    ok i x34 (x30 || (x35 || false)) →
    ok i x35 (x34 || (x36 || false)) →
    ok i x36 (x35 || (x37 || false)) →
    ok i x37 (x31 || (x36 || false)) →
    P8 i x30 x31 x27 x32 ≤ x34.toNat + x35.toNat + x36.toNat + x37.toNat := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem lower (i : Bool) (f : Fin 38 → Bool) (h : valid exampleG i f) :
    target i ≤ weight f := by
  have t0 := cell0 i (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
    (h 0) (h 1) (h 2) (h 5)
  have t1 := cell1 i (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
    (h 3) (h 4) (h 8) (h 9)
  have t2 := cell2 i (f 3) (f 6) (f 7) (f 8) (f 10) (f 11) (f 12) (f 13)
    (h 6) (h 7) (h 10) (h 11)
  have t3 := cell3 i (f 7) (f 11) (f 12) (f 13) (f 14) (f 15) (f 16) (f 17)
    (h 12) (h 13) (h 14) (h 17)
  have t4 := cell4 i (f 14) (f 15) (f 16) (f 17) (f 18) (f 19) (f 20) (f 21)
    (h 15) (h 16) (h 18) (h 21)
  have t5 := cell5 i (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) (f 24) (f 25)
    (h 19) (h 20) (h 24) (h 25)
  have t6 := cell6 i (f 19) (f 22) (f 23) (f 24) (f 26) (f 27) (f 28) (f 29)
    (h 22) (h 23) (h 26) (h 29)
  have t7 := cell7 i (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) (f 32) (f 33)
    (h 27) (h 28) (h 32) (h 33)
  have t8 := cell8 i (f 27) (f 30) (f 31) (f 32) (f 34) (f 35) (f 36) (f 37)
    (h 30) (h 31) (h 34) (h 35) (h 36) (h 37)
  rw [weightEq]
  change target i ≤ ([f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31, f 32, f 33, f 34, f 35, f 36, f 37].map Bool.toNat).sum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simpa only [Nat.add_zero, Nat.add_assoc] using
    splice t0 (splice t1 (splice t2 (splice t3 (splice t4 (splice t5 (splice t6 (splice t7 (t8))))))))

end Hex
