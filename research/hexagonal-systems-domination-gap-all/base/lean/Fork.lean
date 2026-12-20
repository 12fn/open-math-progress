import Result

namespace Hex

-- A terminal hexagon costs two including its shared vertices.
theorem leaf : ∀ (i x y a b c d : Bool),
    ok i a (x || (b || false)) →
    ok i b (a || (c || false)) →
    ok i c (b || (d || false)) →
    ok i d (y || (c || false)) →
    2 ≤ x.toNat + y.toNat + a.toNat + b.toNat + c.toNat + d.toNat := by
  decide +kernel

private theorem combine {a x y z t b c d e j k l m : Nat}
    (u : 2 ≤ x + y + b + c + d + e) (v : 2 ≤ z + t + j + k + l + m)
    (w : a = 5) :
    a ≤ x + (y + (z + (t + (b + (c + (d + (e + (j + (k + (l + (m + 1))))))))))) := by
  omega

private theorem five : ∀ i x y p q, P5 i x y p q = 5 := by decide +kernel

private theorem appendCost {a b c d : Nat} (h : a ≤ b + c) (k : c ≤ d) : a ≤ b + d :=
  h.trans (Nat.add_le_add_left k _)

def forkTarget (i : Bool) : Nat := if i then 11 else 10

theorem forkLower (i : Bool) (f : Fin 34 → Bool) (h : valid fork i f) :
    forkTarget i ≤ weight f := by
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
  have t5 := combine
    (leaf i (f 22) (f 23) (f 26) (f 27) (f 28) (f 29) (h 26) (h 27) (h 28) (h 29))
    (leaf i (f 24) (f 25) (f 30) (f 31) (f 32) (f 33) (h 30) (h 31) (h 32) (h 33))
    (five i (f 19) (f 20) (f 18) (f 21))
  have total := appendCost t0 (appendCost t1 (appendCost t2 (appendCost t3 (appendCost t4 t5))))
  have eq : (forkTarget i).succ = target i := by cases i <;> rfl
  apply Nat.le_of_succ_le_succ
  rw [eq, weightEq]
  change target i ≤ ([f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12,
    f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26,
    f 27, f 28, f 29, f 30, f 31, f 32, f 33].map Bool.toNat).sum + 1
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.add_assoc] using total

def forkD (v : Fin 34) : Bool := [0,4,7,11,15,16,22,25,28,31].contains v
def forkI (v : Fin 34) : Bool := [0,4,6,8,12,16,18,23,25,27,31].contains v

theorem forkDOK : valid fork false forkD ∧ weight forkD = 10 := by
  unfold valid
  decide +kernel

theorem forkIOK : valid fork true forkI ∧ weight forkI = 11 := by
  unfold valid
  decide +kernel

theorem eight :
    (¬ Induced fork hOne ∧ ¬ Induced fork hTwo ∧ ¬ Induced fork bat) ∧
    exactNumber fork false 10 ∧ exactNumber fork true 11 :=
  ⟨forkFree, ⟨⟨forkD,forkDOK⟩,forkLower false⟩,
    ⟨⟨forkI,forkIOK⟩,forkLower true⟩⟩

#print axioms eight

end Hex
