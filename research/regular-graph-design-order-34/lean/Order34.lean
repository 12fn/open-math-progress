import Std

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace Cubic

variable {n : Nat}

def blocks (N : Fin n → List (Fin n)) (R : List (List (Fin n))) :=
  ((List.finRange n).map fun x => x :: N x) ++ R

abbrev SimpleCubic (N : Fin n → List (Fin n)) : Prop :=
  (∀ x ∈ List.finRange n, (N x).length = 3 ∧ (N x).Nodup ∧ x ∉ N x) ∧
  (List.finRange n).Pairwise (fun x y => (x ∈ N y ↔ y ∈ N x))

abbrev GirthAtLeastFive (N : Fin n → List (Fin n)) : Prop :=
  (List.finRange n).Pairwise (fun x y =>
    ((N x).filter fun z => (N y).contains z).length ≤ if y ∈ N x then 0 else 1)

abbrev ToZero (N : Fin n → List (Fin n)) (d : Fin n → Nat) : Prop :=
  ∀ x ∈ List.finRange n, x.val = 0 ∨ ∃ y ∈ N x, d y < d x

abbrev Design (N : Fin n → List (Fin n)) (B : List (List (Fin n))) : Prop :=
  (∀ b ∈ B, b.length = 4 ∧ b.Nodup) ∧
  (∀ x ∈ List.finRange n, (B.countP fun b => b.contains x) = (n+2)/3) ∧
  (List.finRange n).Pairwise (fun x y =>
    (B.countP fun b => b.contains x && b.contains y) = if y ∈ N x then 2 else 1)

def nbr : Fin 34 → List (Fin 34) := fun i =>
  match i.val with
  | 0 => [13, 21, 32]
  | 1 => [14, 22, 33]
  | 2 => [15, 23, 32]
  | 3 => [12, 20, 33]
  | 4 => [9, 20, 27]
  | 5 => [10, 21, 24]
  | 6 => [11, 22, 25]
  | 7 => [8, 23, 26]
  | 8 => [7, 16, 30]
  | 9 => [4, 17, 31]
  | 10 => [5, 18, 28]
  | 11 => [6, 19, 29]
  | 12 => [3, 19, 30]
  | 13 => [0, 16, 31]
  | 14 => [1, 17, 28]
  | 15 => [2, 18, 29]
  | 16 => [8, 13, 25]
  | 17 => [9, 14, 26]
  | 18 => [10, 15, 27]
  | 19 => [11, 12, 24]
  | 20 => [3, 4, 22]
  | 21 => [0, 5, 23]
  | 22 => [1, 6, 20]
  | 23 => [2, 7, 21]
  | 24 => [5, 19, 26]
  | 25 => [6, 16, 27]
  | 26 => [7, 17, 24]
  | 27 => [4, 18, 25]
  | 28 => [10, 14, 30]
  | 29 => [11, 15, 31]
  | 30 => [8, 12, 28]
  | 31 => [9, 13, 29]
  | 32 => [0, 2, 33]
  | 33 => [1, 3, 32]
  | _ => []

def rank : Fin 34 → Nat := fun i => [0, 3, 2, 3, 4, 2, 4, 3, 3, 3, 3, 4, 4, 1, 4, 3, 2, 4, 4, 4, 4, 1, 4, 2, 3, 3, 4, 4, 4, 3, 4, 2, 1, 2][i.val]!

def rest : List (List (Fin 34)) :=
  [[6, 4, 10, 8],
   [7, 5, 11, 9],
   [14, 12, 18, 16],
   [15, 13, 19, 17],
   [0, 6, 7, 12],
   [1, 7, 4, 13],
   [2, 4, 5, 14],
   [3, 5, 6, 15],
   [6, 13, 14, 24],
   [7, 14, 15, 25],
   [4, 15, 12, 26],
   [5, 12, 13, 27],
   [3, 7, 28, 29],
   [0, 4, 29, 30],
   [1, 5, 30, 31],
   [2, 6, 31, 28],
   [4, 16, 24, 32],
   [5, 17, 25, 33],
   [6, 18, 26, 32],
   [7, 19, 27, 33],
   [4, 19, 21, 28],
   [5, 16, 22, 29],
   [6, 17, 23, 30],
   [7, 18, 20, 31],
   [5, 8, 20, 32],
   [6, 9, 21, 33],
   [7, 10, 22, 32],
   [4, 11, 23, 33],
   [11, 27, 28, 32],
   [8, 24, 29, 33],
   [9, 25, 30, 32],
   [10, 26, 31, 33],
   [12, 17, 29, 32],
   [13, 18, 30, 33],
   [14, 19, 31, 32],
   [15, 16, 28, 33],
   [0, 15, 20, 24],
   [1, 12, 21, 25],
   [2, 13, 22, 26],
   [3, 14, 23, 27],
   [2, 9, 10, 12],
   [3, 10, 11, 13],
   [0, 11, 8, 14],
   [1, 8, 9, 15],
   [10, 16, 17, 20],
   [11, 17, 18, 21],
   [8, 18, 19, 22],
   [9, 19, 16, 23],
   [13, 20, 23, 28],
   [14, 21, 20, 29],
   [15, 22, 21, 30],
   [12, 23, 22, 31],
   [1, 2, 11, 16],
   [2, 3, 8, 17],
   [3, 0, 9, 18],
   [0, 1, 10, 19],
   [0, 25, 26, 28],
   [1, 26, 27, 29],
   [2, 27, 24, 30],
   [3, 24, 25, 31],
   [9, 22, 24, 28],
   [10, 23, 25, 29],
   [11, 20, 26, 30],
   [8, 21, 27, 31],
   [1, 18, 23, 24],
   [2, 19, 20, 25],
   [3, 16, 21, 26],
   [0, 17, 22, 27]]


theorem cubic : SimpleCubic nbr := by decide +kernel
theorem girth : GirthAtLeastFive nbr := by decide +kernel
theorem connected : ToZero nbr rank := by decide +kernel
theorem multiplicities : Design nbr (blocks nbr rest) := by decide +kernel

theorem exists_order_34 :
    ∃ (N : Fin 34 → List (Fin 34)) (R : List (List (Fin 34))) (d : Fin 34 → Nat),
      SimpleCubic N ∧ GirthAtLeastFive N ∧ ToZero N d ∧ Design N (blocks N R) :=
  ⟨nbr, rest, rank, cubic, girth, connected, multiplicities⟩

#print axioms exists_order_34

end Cubic
