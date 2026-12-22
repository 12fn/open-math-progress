import Std
namespace Morgan

-- A list of intersection sizes for a subset of at most six treatments.
def hits (L : List (Fin 7)) := (L.map Fin.val).sum
def pairs (L : List (Fin 7)) := (L.map fun x => x.val * (x.val - 1) / 2).sum

theorem tangent (a : Fin 4) (x : Fin 7) :
    a.val * x.val ≤ x.val * (x.val - 1) / 2 + a.val * (a.val + 1) / 2 := by
  revert a x
  decide +kernel

theorem bound (a : Fin 4) (L : List (Fin 7)) :
    a.val * hits L ≤ pairs L + L.length * (a.val * (a.val + 1) / 2) := by
  induction L with
  | nil => simp [hits, pairs]
  | cons x xs ih =>
    have h := tangent a x
    unfold hits pairs at *
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

def feasible (b slots total : Nat) : Prop :=
  ∃ L : List (Fin 7), L.length = b ∧ hits L = slots ∧ pairs L = total

theorem exclude (a : Fin 4) (b slots total : Nat)
    (gap : total + b * (a.val * (a.val + 1) / 2) < a.val * slots) :
    ¬ feasible b slots total := by
  rintro ⟨L, rfl, rfl, rfl⟩
  exact Nat.not_lt_of_ge (bound a L) gap

#print axioms exclude

-- Subset [0, 1, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g7 : ¬ feasible 12 18 (List.sum [1, 2, 2]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g7

-- Subset [0, 1, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g8 : ¬ feasible 12 18 (List.sum [1, 2, 2]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g8

-- Subset [0, 1, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g9 : ¬ feasible 12 18 (List.sum [1, 2, 2]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g9

-- Subset [0, 1, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g10 : ¬ feasible 12 18 (List.sum [1, 2, 2]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g10

-- Subset [0, 1, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g11 : ¬ feasible 12 18 (List.sum [1, 2, 2]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g11

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g12 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g12

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g13 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 2, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g13

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g14 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 3, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g14

-- Subset [0, 1, 2, 4, 5], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g15 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 3, 2, 2, 2, 2, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g15

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g16 : ¬ feasible 12 30 (List.sum [2, 2, 3, 2, 3, 2, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g16

-- Subset [0, 1, 2, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g17 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 2, 2, 2, 2, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g17

-- Subset [0, 1, 2, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g18 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 3, 2, 2, 2, 2, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g18

-- Subset [0, 1, 2, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g19 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 2, 3, 2, 2, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g19

-- Subset [0, 1, 2, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g20 : ¬ feasible 12 30 (List.sum [2, 2, 2, 3, 2, 3, 2, 2, 2, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g20

-- Subset [0, 1, 2, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g22 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 3, 2, 2, 2, 3, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g22

-- Subset [0, 1, 3, 6, 8], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g23 : ¬ feasible 12 30 (List.sum [2, 2, 2, 3, 2, 2, 2, 3, 2, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g23

-- Subset [0, 1, 4, 5, 6], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g25 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 2, 3, 2, 3, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g25

-- Subset [0, 1, 4, 5, 8], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g26 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 3, 2, 2, 3, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g26

-- Subset [0, 1, 4, 5, 6], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g28 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 2, 2, 2, 3, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g28

-- Subset [0, 1, 4, 5, 6], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g29 : ¬ feasible 12 30 (List.sum [2, 2, 2, 3, 2, 2, 2, 2, 3, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g29

-- Subset [0, 2, 3, 4, 5], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g34 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 3, 2, 2, 2, 2, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g34

-- Subset [0, 2, 3, 4, 5], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g35 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 2, 3, 2, 3, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g35

-- Subset [0, 2, 3, 4, 5], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g36 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 3, 2, 2, 3, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g36

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g38 : ¬ feasible 12 30 (List.sum [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g38

-- Subset [0, 6, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g39 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 1, 1, 1, 1, 1, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g39

-- Subset [0, 1, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g40 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 1, 1, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g40

-- Subset [0, 1, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g41 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 1, 1, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g41

-- Subset [0, 3, 4, 5, 6], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g42 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 2, 2, 1, 1, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g42

-- Subset [0, 1, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g43 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 1, 1, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g43

-- Subset [0, 1, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g44 : ¬ feasible 12 30 (List.sum [1, 2, 2, 2, 2, 2, 2, 1, 1, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g44

-- Subset [0, 1, 2, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g45 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 2, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g45

-- Subset [0, 1, 6, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g46 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g46

-- Subset [0, 2, 3, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g47 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 1, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g47

-- Subset [6, 7, 8], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g48 : ¬ feasible 12 18 (List.sum [1, 1, 1]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g48

-- Subset [2, 3, 4], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g49 : ¬ feasible 12 18 (List.sum [1, 1, 1]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g49

-- Subset [0, 1, 2], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g50 : ¬ feasible 12 18 (List.sum [1, 1, 1]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g50

-- Subset [0, 1, 2], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g51 : ¬ feasible 12 18 (List.sum [1, 1, 1]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g51

-- Subset [0, 6, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g52 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 1, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g52

-- Subset [0, 2, 3, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g53 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 1, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g53

-- Subset [0, 3, 4, 7, 8], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g54 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 1, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g54

-- Subset [0, 4, 5, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g55 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 3, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g55

-- Subset [0, 1, 2, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g56 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 3, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g56

-- Subset [0, 2, 4, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g57 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 2, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g57

-- Subset [0, 1, 5, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g58 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g58

-- Subset [0, 1, 4, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g59 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 3, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g59

-- Subset [0, 1, 5, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g60 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g60

-- Subset [0, 1, 2, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g61 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 3, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g61

-- Subset [0, 1, 2, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g62 : ¬ feasible 12 30 (List.sum [2, 3, 2, 2, 3, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g62

-- Subset [0, 2, 5, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g63 : ¬ feasible 12 30 (List.sum [2, 2, 2, 2, 2, 2, 2, 2, 2, 1]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g63

-- Subset [0, 1, 2, 7, 8], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g64 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 1, 2, 2, 2, 2, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g64

-- Subset [0, 1, 2, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g65 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 2, 2, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g65

-- Subset [0, 2, 6, 7, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g66 : ¬ feasible 12 30 (List.sum [3, 3, 3, 2, 2, 2, 2, 1, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g66

-- Subset [0, 1, 6, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g67 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 2, 2, 3]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g67

-- Subset [0, 2, 3, 7, 8], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g68 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 1, 2, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g68

-- Subset [0, 1, 2, 3, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g69 : ¬ feasible 12 30 (List.sum [3, 3, 1, 2, 1, 3, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g69

-- Subset [0, 1, 2, 3, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g70 : ¬ feasible 12 30 (List.sum [1, 3, 3, 2, 3, 3, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g70

-- Subset [0, 1, 2, 3, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g71 : ¬ feasible 12 30 (List.sum [1, 3, 3, 2, 3, 3, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g71

-- Subset [0, 1, 3, 4, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g72 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g72

-- Subset [0, 1, 2, 4, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g73 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 2, 2, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g73

-- Subset [0, 1, 2, 3, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g74 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 2, 3, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g74

-- Subset [0, 1, 2, 4, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g75 : ¬ feasible 12 30 (List.sum [2, 3, 2, 2, 3, 2, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g75

-- Subset [0, 1, 2, 7, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g76 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 2, 2, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g76

-- Subset [0, 1, 2, 7, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g77 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 2, 2, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g77

-- Subset [0, 1, 2, 7, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g78 : ¬ feasible 12 30 (List.sum [2, 3, 2, 2, 3, 2, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g78

-- Subset [0, 1, 5, 6, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g79 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g79

-- Subset [0, 1, 5, 6, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g80 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 2, 2, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g80

-- Subset [0, 1, 5, 6, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g81 : ¬ feasible 12 30 (List.sum [3, 2, 2, 2, 3, 2, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g81

-- Subset [0, 1, 5, 6, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g82 : ¬ feasible 12 30 (List.sum [3, 3, 2, 2, 2, 2, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g82

-- Subset [0, 5, 6, 7, 8], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g83 : ¬ feasible 12 30 (List.sum [3, 3, 1, 2, 1, 3, 2, 3, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g83

-- Subset [0, 1, 2, 3, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g84 : ¬ feasible 12 30 (List.sum [1, 3, 3, 2, 3, 3, 2, 1, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g84

-- Subset [0, 1, 4, 6, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g85 : ¬ feasible 12 30 (List.sum [1, 3, 3, 2, 3, 3, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g85

-- Subset [0, 1, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g86 : ¬ feasible 12 18 (List.sum [1, 2, 2]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g86

-- Subset [0, 1, 2, 5, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g87 : ¬ feasible 12 30 (List.sum [1, 3, 3, 2, 3, 3, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g87

-- Subset [0, 1, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g88 : ¬ feasible 12 18 (List.sum [1, 2, 2]) := by
  apply exclude 1
  decide +kernel
#print axioms no_10_6_5_12_g88

-- Subset [0, 1, 4, 5, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_12_g89 : ¬ feasible 12 30 (List.sum [1, 3, 3, 2, 3, 3, 2, 2, 2, 2]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_12_g89

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_10_6_5_30_g38 : ¬ feasible 30 75 (List.sum [5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_30_g38

-- Subset [0, 6, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_30_g39 : ¬ feasible 30 75 (List.sum [6, 6, 6, 6, 5, 5, 5, 5, 5, 5]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_30_g39

-- Subset [0, 1, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_30_g40 : ¬ feasible 30 75 (List.sum [7, 6, 6, 6, 6, 6, 6, 5, 5, 5]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_30_g40

-- Subset [0, 1, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_30_g41 : ¬ feasible 30 75 (List.sum [7, 6, 6, 6, 6, 6, 6, 5, 5, 5]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_30_g41

-- Subset [0, 3, 4, 5, 6], unordered pairs in lexicographic order.
theorem no_10_6_5_30_g42 : ¬ feasible 30 75 (List.sum [6, 6, 6, 6, 6, 6, 6, 5, 5, 5]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_30_g42

-- Subset [0, 1, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_30_g43 : ¬ feasible 30 75 (List.sum [7, 6, 6, 6, 6, 6, 6, 5, 5, 5]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_30_g43

-- Subset [0, 1, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_30_g44 : ¬ feasible 30 75 (List.sum [5, 6, 6, 6, 6, 6, 6, 5, 5, 5]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_30_g44

-- Subset [0, 6, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_30_g52 : ¬ feasible 30 75 (List.sum [6, 6, 6, 6, 5, 6, 6, 6, 6, 5]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_30_g52

-- Subset [0, 2, 5, 6, 7], unordered pairs in lexicographic order.
theorem no_10_6_5_30_g63 : ¬ feasible 30 75 (List.sum [6, 6, 6, 6, 6, 6, 6, 6, 6, 5]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_30_g63

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_10_6_5_48_g38 : ¬ feasible 48 120 (List.sum [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_48_g38

-- Subset [0, 6, 7, 8, 9], unordered pairs in lexicographic order.
theorem no_10_6_5_48_g39 : ¬ feasible 48 120 (List.sum [10, 10, 10, 10, 9, 9, 9, 9, 9, 9]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_48_g39

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_10_6_5_66_g38 : ¬ feasible 66 165 (List.sum [13, 13, 13, 13, 13, 13, 13, 13, 13, 13]) := by
  apply exclude 2
  decide +kernel
#print axioms no_10_6_5_66_g38

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_13_4_5_26_g1 : ¬ feasible 26 50 (List.sum [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) := by
  apply exclude 1
  decide +kernel
#print axioms no_13_4_5_26_g1

-- Subset [0, 1, 2, 3, 4, 5], unordered pairs in lexicographic order.
theorem no_14_3_7_14_g1 : ¬ feasible 14 42 (List.sum [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) := by
  apply exclude 3
  decide +kernel
#print axioms no_14_3_7_14_g1

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_14_5_7_6_g1 : ¬ feasible 6 15 (List.sum [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by
  apply exclude 2
  decide +kernel
#print axioms no_14_5_7_6_g1

-- Subset [0, 1, 2, 3, 4], unordered pairs in lexicographic order.
theorem no_14_5_7_32_g1 : ¬ feasible 32 80 (List.sum [6, 6, 6, 6, 6, 6, 6, 6, 6, 6]) := by
  apply exclude 2
  decide +kernel
#print axioms no_14_5_7_32_g1

end Morgan
