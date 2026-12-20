import Std

/-!
Finite witnesses for the 0/1 convention of Michel, equation (1).
Rows run top to bottom. Column zero is the rightmost bit.
-/
namespace Marks

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 100000

def total (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | x+1 => total f x + f x

def row (m : List Nat) (n i : Nat) : Nat :=
 if i < n then m.getD i 0 % (2^n) else 0

def pix (m : List Nat) (n i j : Nat) : Nat :=
 ((row m n i).testBit j).toNat

theorem padding (m : List Nat) (n i j : Nat) (h : n ≤ i ∨ n ≤ j) :
    pix m n i j = 0 := by
  unfold pix row
  split
  · rw [Nat.testBit_mod_two_pow]
    have h' : ¬ j < n := by omega
    simp [h']
  · simp

-- (a,b) represents shift (a-(n-1),b-(n-1)) over the integers.
def corr (m : List Nat) (n a b : Nat) : Nat :=
 total (fun i => total (fun j =>
   if i+a < n-1 ∨ j+b < n-1 then 0 else
   pix m n i j * pix m n (i+a-(n-1)) (j+b-(n-1))) n) n

def maximum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | x+1 => Nat.max (maximum f x) (f x)

def lineMax (f : Nat → Nat → Nat) (n i : Nat) : Nat :=
 maximum (fun j =>
   if i == n-1 && j == n-1 then 0 else f i j) (n+n-1)

def side (f : Nat → Nat → Nat) (n : Nat) : Nat :=
 maximum (lineMax f n) (n+n-1)

theorem extendMax {f : Nat → Nat} {k s t : Nat}
    (h : maximum f k = s) (g : f k = t) : maximum f (k+1) = Nat.max s t := by
  rw [maximum, h, g]

def sidelobe (m : List Nat) (n : Nat) : Nat := side (corr m n) n

def peak (m : List Nat) (n : Nat) : Nat := corr m n (n-1) (n-1)

def Q (m : List Nat) (n : Nat) : Nat := peak m n - sidelobe m n

def square (m : List Nat) (n : Nat) : Prop :=
 m.length = n ∧ m.all (fun r => decide (r < 2^n)) = true

instance (m : List Nat) (n : Nat) : Decidable (square m n) := by
 unfold square
 infer_instance

def pop : Nat → Nat → Nat
 | 0, _ => 0
 | k+1, z => if z == 0 then 0 else (z % 2) + pop k (z >>> 1)

theorem total_zero (k : Nat) : total (fun _ => 0) k = 0 := by
  induction k <;> simp_all [total]

theorem total_shift (f : Nat → Nat) (k : Nat) :
    total f (k+1) = f 0 + total (fun j => f (1+j)) k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih, total]
    rw [Nat.add_comm 1 k, Nat.add_assoc]

theorem pop_spec (k z : Nat) :
    pop k z = total (fun j => (z.testBit j).toNat) k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases hz : z = 0
    · subst z
      simp [pop, total_zero]
    rw [pop, if_neg (by simp [hz]), ih, total_shift (fun j => (z.testBit j).toNat) k]
    simp only [Nat.testBit_shiftRight, Nat.testBit_zero]
    have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases h with h|h <;> simp [h]

def fast (m : List Nat) (n a b : Nat) : Nat :=
 total (fun i => if i+a < n-1 then 0 else
   pop n (row m n i &&& ((row m n (i+a-(n-1)) <<< (n-1)) >>> b))) n

theorem corr_eq (m : List Nat) (n : Nat) : corr m n = fast m n := by
  funext a b
  unfold corr fast
  apply congrArg (fun f => total f n)
  funext i
  by_cases h : i+a < n-1
  · simp [h, total_zero]
  rw [if_neg h, pop_spec]
  apply congrArg (fun f => total f n)
  funext j
  simp only [h, false_or, Nat.testBit_and, Nat.testBit_shiftRight,
             Nat.testBit_shiftLeft, Nat.add_comm b j, pix]
  by_cases h' : j+b < n-1
  · simp [h', Nat.not_le_of_lt h']
  have hand (x y : Bool) : x.toNat * y.toNat = (x && y).toNat := by cases x <;> cases y <;> rfl
  simp [h', Nat.le_of_not_lt h', hand]

theorem from_lines {m : List Nat} {n s : Nat}
    (h : maximum (lineMax (fast m n) n) (n+n-1) = s) :
    sidelobe m n = s :=
  Eq.trans (congrArg (fun f => side f n) (corr_eq m n)) h

theorem conclude {m : List Nat} {n p s d : Nat} {R : Nat → Prop}
    (h : square m n ∧ peak m n = p) (g : sidelobe m n = s)
    (val : p - s = d ∧ R (p-s)) :
    square m n ∧ peak m n = p ∧ sidelobe m n = s ∧ Q m n = d ∧ R (Q m n) := by
  refine ⟨h.1, h.2, g, ?_⟩
  unfold Q
  rw [h.2, g]
  exact val

def m7 : List Nat :=
 [0b1110111,
  0b1001101,
  0b1000111,
  0b0100010,
  0b1110001,
  0b1011001,
  0b1110111]

private theorem cell7_0 : lineMax (fast m7 7) 7 0 = 6 := by decide +kernel
private theorem cell7_1 : lineMax (fast m7 7) 7 1 = 6 := by decide +kernel
private theorem cell7_2 : lineMax (fast m7 7) 7 2 = 11 := by decide +kernel
private theorem cell7_3 : lineMax (fast m7 7) 7 3 = 8 := by decide +kernel
private theorem cell7_4 : lineMax (fast m7 7) 7 4 = 10 := by decide +kernel
private theorem cell7_5 : lineMax (fast m7 7) 7 5 = 14 := by decide +kernel
private theorem cell7_6 : lineMax (fast m7 7) 7 6 = 14 := by decide +kernel
private theorem cell7_7 : lineMax (fast m7 7) 7 7 = 14 := by decide +kernel
private theorem cell7_8 : lineMax (fast m7 7) 7 8 = 10 := by decide +kernel
private theorem cell7_9 : lineMax (fast m7 7) 7 9 = 8 := by decide +kernel
private theorem cell7_10 : lineMax (fast m7 7) 7 10 = 11 := by decide +kernel
private theorem cell7_11 : lineMax (fast m7 7) 7 11 = 6 := by decide +kernel
private theorem cell7_12 : lineMax (fast m7 7) 7 12 = 6 := by decide +kernel

theorem side7 : sidelobe m7 7 = 14 := by
  have h : maximum (lineMax (fast m7 7) 7) 0 = 0 := rfl
  have h := extendMax h cell7_0
  have h := extendMax h cell7_1
  have h := extendMax h cell7_2
  have h := extendMax h cell7_3
  have h := extendMax h cell7_4
  have h := extendMax h cell7_5
  have h := extendMax h cell7_6
  have h := extendMax h cell7_7
  have h := extendMax h cell7_8
  have h := extendMax h cell7_9
  have h := extendMax h cell7_10
  have h := extendMax h cell7_11
  have h := extendMax h cell7_12
  exact from_lines (n := 7) (m := m7) (s := 14) h

theorem check7 : square m7 7 ∧ peak m7 7 = 30 ∧
    sidelobe m7 7 = 14 ∧ Q m7 7 = 16 ∧ Q m7 7 < 18 := by
  exact conclude (n := 7) (m := m7) (p := 30) (s := 14) (d := 16)
    (R := fun q => q < 18)
    (by decide +kernel) side7 (by decide +kernel)

#print axioms check7

def m13 : List Nat :=
 [0b1111101111111,
  0b1001010100011,
  0b1010110011001,
  0b1101001010110,
  0b1010101100101,
  0b0110010101101,
  0b1001101010011,
  0b1100110011010,
  0b1011001100011,
  0b1010010101101,
  0b1001110001101,
  0b1101001110011,
  0b1110111011111]

private theorem cell13_0 : lineMax (fast m13 13) 13 0 = 10 := by decide +kernel
private theorem cell13_1 : lineMax (fast m13 13) 13 1 = 12 := by decide +kernel
private theorem cell13_2 : lineMax (fast m13 13) 13 2 = 18 := by decide +kernel
private theorem cell13_3 : lineMax (fast m13 13) 13 3 = 19 := by decide +kernel
private theorem cell13_4 : lineMax (fast m13 13) 13 4 = 28 := by decide +kernel
private theorem cell13_5 : lineMax (fast m13 13) 13 5 = 29 := by decide +kernel
private theorem cell13_6 : lineMax (fast m13 13) 13 6 = 28 := by decide +kernel
private theorem cell13_7 : lineMax (fast m13 13) 13 7 = 41 := by decide +kernel
private theorem cell13_8 : lineMax (fast m13 13) 13 8 = 42 := by decide +kernel
private theorem cell13_9 : lineMax (fast m13 13) 13 9 = 42 := by decide +kernel
private theorem cell13_10 : lineMax (fast m13 13) 13 10 = 42 := by decide +kernel
private theorem cell13_11 : lineMax (fast m13 13) 13 11 = 43 := by decide +kernel
private theorem cell13_12 : lineMax (fast m13 13) 13 12 = 42 := by decide +kernel
private theorem cell13_13 : lineMax (fast m13 13) 13 13 = 43 := by decide +kernel
private theorem cell13_14 : lineMax (fast m13 13) 13 14 = 42 := by decide +kernel
private theorem cell13_15 : lineMax (fast m13 13) 13 15 = 42 := by decide +kernel
private theorem cell13_16 : lineMax (fast m13 13) 13 16 = 42 := by decide +kernel
private theorem cell13_17 : lineMax (fast m13 13) 13 17 = 41 := by decide +kernel
private theorem cell13_18 : lineMax (fast m13 13) 13 18 = 28 := by decide +kernel
private theorem cell13_19 : lineMax (fast m13 13) 13 19 = 29 := by decide +kernel
private theorem cell13_20 : lineMax (fast m13 13) 13 20 = 28 := by decide +kernel
private theorem cell13_21 : lineMax (fast m13 13) 13 21 = 19 := by decide +kernel
private theorem cell13_22 : lineMax (fast m13 13) 13 22 = 18 := by decide +kernel
private theorem cell13_23 : lineMax (fast m13 13) 13 23 = 12 := by decide +kernel
private theorem cell13_24 : lineMax (fast m13 13) 13 24 = 10 := by decide +kernel

theorem side13 : sidelobe m13 13 = 43 := by
  have h : maximum (lineMax (fast m13 13) 13) 0 = 0 := rfl
  have h := extendMax h cell13_0
  have h := extendMax h cell13_1
  have h := extendMax h cell13_2
  have h := extendMax h cell13_3
  have h := extendMax h cell13_4
  have h := extendMax h cell13_5
  have h := extendMax h cell13_6
  have h := extendMax h cell13_7
  have h := extendMax h cell13_8
  have h := extendMax h cell13_9
  have h := extendMax h cell13_10
  have h := extendMax h cell13_11
  have h := extendMax h cell13_12
  have h := extendMax h cell13_13
  have h := extendMax h cell13_14
  have h := extendMax h cell13_15
  have h := extendMax h cell13_16
  have h := extendMax h cell13_17
  have h := extendMax h cell13_18
  have h := extendMax h cell13_19
  have h := extendMax h cell13_20
  have h := extendMax h cell13_21
  have h := extendMax h cell13_22
  have h := extendMax h cell13_23
  have h := extendMax h cell13_24
  exact from_lines (n := 13) (m := m13) (s := 43) h

theorem check13 : square m13 13 ∧ peak m13 13 = 100 ∧
    sidelobe m13 13 = 43 ∧ Q m13 13 = 57 ∧ Q m13 13 > 52 := by
  exact conclude (n := 13) (m := m13) (p := 100) (s := 43) (d := 57)
    (R := fun q => q > 52)
    (by decide +kernel) side13 (by decide +kernel)

#print axioms check13

def m14 : List Nat :=
 [0b11111111101111,
  0b11010010110011,
  0b10011100011010,
  0b11100011100101,
  0b10101101001101,
  0b10101100110011,
  0b11010011001010,
  0b10011010101101,
  0b11010101010011,
  0b01100100110101,
  0b10101011000111,
  0b10011001011001,
  0b11100110101011,
  0b11011101111111]

private theorem cell14_0 : lineMax (fast m14 14) 14 0 = 11 := by decide +kernel
private theorem cell14_1 : lineMax (fast m14 14) 14 1 = 16 := by decide +kernel
private theorem cell14_2 : lineMax (fast m14 14) 14 2 = 19 := by decide +kernel
private theorem cell14_3 : lineMax (fast m14 14) 14 3 = 23 := by decide +kernel
private theorem cell14_4 : lineMax (fast m14 14) 14 4 = 28 := by decide +kernel
private theorem cell14_5 : lineMax (fast m14 14) 14 5 = 29 := by decide +kernel
private theorem cell14_6 : lineMax (fast m14 14) 14 6 = 39 := by decide +kernel
private theorem cell14_7 : lineMax (fast m14 14) 14 7 = 44 := by decide +kernel
private theorem cell14_8 : lineMax (fast m14 14) 14 8 = 46 := by decide +kernel
private theorem cell14_9 : lineMax (fast m14 14) 14 9 = 51 := by decide +kernel
private theorem cell14_10 : lineMax (fast m14 14) 14 10 = 51 := by decide +kernel
private theorem cell14_11 : lineMax (fast m14 14) 14 11 = 52 := by decide +kernel
private theorem cell14_12 : lineMax (fast m14 14) 14 12 = 52 := by decide +kernel
private theorem cell14_13 : lineMax (fast m14 14) 14 13 = 52 := by decide +kernel
private theorem cell14_14 : lineMax (fast m14 14) 14 14 = 52 := by decide +kernel
private theorem cell14_15 : lineMax (fast m14 14) 14 15 = 52 := by decide +kernel
private theorem cell14_16 : lineMax (fast m14 14) 14 16 = 51 := by decide +kernel
private theorem cell14_17 : lineMax (fast m14 14) 14 17 = 51 := by decide +kernel
private theorem cell14_18 : lineMax (fast m14 14) 14 18 = 46 := by decide +kernel
private theorem cell14_19 : lineMax (fast m14 14) 14 19 = 44 := by decide +kernel
private theorem cell14_20 : lineMax (fast m14 14) 14 20 = 39 := by decide +kernel
private theorem cell14_21 : lineMax (fast m14 14) 14 21 = 29 := by decide +kernel
private theorem cell14_22 : lineMax (fast m14 14) 14 22 = 28 := by decide +kernel
private theorem cell14_23 : lineMax (fast m14 14) 14 23 = 23 := by decide +kernel
private theorem cell14_24 : lineMax (fast m14 14) 14 24 = 19 := by decide +kernel
private theorem cell14_25 : lineMax (fast m14 14) 14 25 = 16 := by decide +kernel
private theorem cell14_26 : lineMax (fast m14 14) 14 26 = 11 := by decide +kernel

theorem side14 : sidelobe m14 14 = 52 := by
  have h : maximum (lineMax (fast m14 14) 14) 0 = 0 := rfl
  have h := extendMax h cell14_0
  have h := extendMax h cell14_1
  have h := extendMax h cell14_2
  have h := extendMax h cell14_3
  have h := extendMax h cell14_4
  have h := extendMax h cell14_5
  have h := extendMax h cell14_6
  have h := extendMax h cell14_7
  have h := extendMax h cell14_8
  have h := extendMax h cell14_9
  have h := extendMax h cell14_10
  have h := extendMax h cell14_11
  have h := extendMax h cell14_12
  have h := extendMax h cell14_13
  have h := extendMax h cell14_14
  have h := extendMax h cell14_15
  have h := extendMax h cell14_16
  have h := extendMax h cell14_17
  have h := extendMax h cell14_18
  have h := extendMax h cell14_19
  have h := extendMax h cell14_20
  have h := extendMax h cell14_21
  have h := extendMax h cell14_22
  have h := extendMax h cell14_23
  have h := extendMax h cell14_24
  have h := extendMax h cell14_25
  have h := extendMax h cell14_26
  exact from_lines (n := 14) (m := m14) (s := 52) h

theorem check14 : square m14 14 ∧ peak m14 14 = 118 ∧
    sidelobe m14 14 = 52 ∧ Q m14 14 = 66 ∧ Q m14 14 > 56 := by
  exact conclude (n := 14) (m := m14) (p := 118) (s := 52) (d := 66)
    (R := fun q => q > 56)
    (by decide +kernel) side14 (by decide +kernel)

#print axioms check14

def m15 : List Nat :=
 [0b111110111110111,
  0b110011100011011,
  0b101100011100101,
  0b101011001001101,
  0b110101011011001,
  0b010110100100110,
  0b110001010110011,
  0b101010110001101,
  0b101110001101001,
  0b101001101010011,
  0b110010100101011,
  0b010110011010101,
  0b101101010001101,
  0b110001100110011,
  0b111110111111111]

private theorem cell15_0 : lineMax (fast m15 15) 15 0 = 13 := by decide +kernel
private theorem cell15_1 : lineMax (fast m15 15) 15 1 = 15 := by decide +kernel
private theorem cell15_2 : lineMax (fast m15 15) 15 2 = 21 := by decide +kernel
private theorem cell15_3 : lineMax (fast m15 15) 15 3 = 23 := by decide +kernel
private theorem cell15_4 : lineMax (fast m15 15) 15 4 = 28 := by decide +kernel
private theorem cell15_5 : lineMax (fast m15 15) 15 5 = 37 := by decide +kernel
private theorem cell15_6 : lineMax (fast m15 15) 15 6 = 37 := by decide +kernel
private theorem cell15_7 : lineMax (fast m15 15) 15 7 = 42 := by decide +kernel
private theorem cell15_8 : lineMax (fast m15 15) 15 8 = 46 := by decide +kernel
private theorem cell15_9 : lineMax (fast m15 15) 15 9 = 54 := by decide +kernel
private theorem cell15_10 : lineMax (fast m15 15) 15 10 = 56 := by decide +kernel
private theorem cell15_11 : lineMax (fast m15 15) 15 11 = 57 := by decide +kernel
private theorem cell15_12 : lineMax (fast m15 15) 15 12 = 57 := by decide +kernel
private theorem cell15_13 : lineMax (fast m15 15) 15 13 = 57 := by decide +kernel
private theorem cell15_14 : lineMax (fast m15 15) 15 14 = 57 := by decide +kernel
private theorem cell15_15 : lineMax (fast m15 15) 15 15 = 57 := by decide +kernel
private theorem cell15_16 : lineMax (fast m15 15) 15 16 = 57 := by decide +kernel
private theorem cell15_17 : lineMax (fast m15 15) 15 17 = 57 := by decide +kernel
private theorem cell15_18 : lineMax (fast m15 15) 15 18 = 56 := by decide +kernel
private theorem cell15_19 : lineMax (fast m15 15) 15 19 = 54 := by decide +kernel
private theorem cell15_20 : lineMax (fast m15 15) 15 20 = 46 := by decide +kernel
private theorem cell15_21 : lineMax (fast m15 15) 15 21 = 42 := by decide +kernel
private theorem cell15_22 : lineMax (fast m15 15) 15 22 = 37 := by decide +kernel
private theorem cell15_23 : lineMax (fast m15 15) 15 23 = 37 := by decide +kernel
private theorem cell15_24 : lineMax (fast m15 15) 15 24 = 28 := by decide +kernel
private theorem cell15_25 : lineMax (fast m15 15) 15 25 = 23 := by decide +kernel
private theorem cell15_26 : lineMax (fast m15 15) 15 26 = 21 := by decide +kernel
private theorem cell15_27 : lineMax (fast m15 15) 15 27 = 15 := by decide +kernel
private theorem cell15_28 : lineMax (fast m15 15) 15 28 = 13 := by decide +kernel

theorem side15 : sidelobe m15 15 = 57 := by
  have h : maximum (lineMax (fast m15 15) 15) 0 = 0 := rfl
  have h := extendMax h cell15_0
  have h := extendMax h cell15_1
  have h := extendMax h cell15_2
  have h := extendMax h cell15_3
  have h := extendMax h cell15_4
  have h := extendMax h cell15_5
  have h := extendMax h cell15_6
  have h := extendMax h cell15_7
  have h := extendMax h cell15_8
  have h := extendMax h cell15_9
  have h := extendMax h cell15_10
  have h := extendMax h cell15_11
  have h := extendMax h cell15_12
  have h := extendMax h cell15_13
  have h := extendMax h cell15_14
  have h := extendMax h cell15_15
  have h := extendMax h cell15_16
  have h := extendMax h cell15_17
  have h := extendMax h cell15_18
  have h := extendMax h cell15_19
  have h := extendMax h cell15_20
  have h := extendMax h cell15_21
  have h := extendMax h cell15_22
  have h := extendMax h cell15_23
  have h := extendMax h cell15_24
  have h := extendMax h cell15_25
  have h := extendMax h cell15_26
  have h := extendMax h cell15_27
  have h := extendMax h cell15_28
  exact from_lines (n := 15) (m := m15) (s := 57) h

theorem check15 : square m15 15 ∧ peak m15 15 = 132 ∧
    sidelobe m15 15 = 57 ∧ Q m15 15 = 75 ∧ Q m15 15 > 62 := by
  exact conclude (n := 15) (m := m15) (p := 132) (s := 57) (d := 75)
    (R := fun q => q > 62)
    (by decide +kernel) side15 (by decide +kernel)

#print axioms check15

def m17 : List Nat :=
 [0b11111101111111111,
  0b11001010101100111,
  0b10110110001010101,
  0b10110010110011001,
  0b11001101010101011,
  0b10101101001100011,
  0b01110001110011101,
  0b10001110001100101,
  0b11010010110010101,
  0b10011010110011011,
  0b11100101001101001,
  0b11001101001010110,
  0b10110010110101101,
  0b10011010011010011,
  0b11100011100110101,
  0b11001100010101011,
  0b11111111111011111]

private theorem cell17_0 : lineMax (fast m17 17) 17 0 = 15 := by decide +kernel
private theorem cell17_1 : lineMax (fast m17 17) 17 1 = 18 := by decide +kernel
private theorem cell17_2 : lineMax (fast m17 17) 17 2 = 24 := by decide +kernel
private theorem cell17_3 : lineMax (fast m17 17) 17 3 = 27 := by decide +kernel
private theorem cell17_4 : lineMax (fast m17 17) 17 4 = 34 := by decide +kernel
private theorem cell17_5 : lineMax (fast m17 17) 17 5 = 44 := by decide +kernel
private theorem cell17_6 : lineMax (fast m17 17) 17 6 = 48 := by decide +kernel
private theorem cell17_7 : lineMax (fast m17 17) 17 7 = 48 := by decide +kernel
private theorem cell17_8 : lineMax (fast m17 17) 17 8 = 54 := by decide +kernel
private theorem cell17_9 : lineMax (fast m17 17) 17 9 = 55 := by decide +kernel
private theorem cell17_10 : lineMax (fast m17 17) 17 10 = 77 := by decide +kernel
private theorem cell17_11 : lineMax (fast m17 17) 17 11 = 74 := by decide +kernel
private theorem cell17_12 : lineMax (fast m17 17) 17 12 = 77 := by decide +kernel
private theorem cell17_13 : lineMax (fast m17 17) 17 13 = 77 := by decide +kernel
private theorem cell17_14 : lineMax (fast m17 17) 17 14 = 78 := by decide +kernel
private theorem cell17_15 : lineMax (fast m17 17) 17 15 = 78 := by decide +kernel
private theorem cell17_16 : lineMax (fast m17 17) 17 16 = 78 := by decide +kernel
private theorem cell17_17 : lineMax (fast m17 17) 17 17 = 78 := by decide +kernel
private theorem cell17_18 : lineMax (fast m17 17) 17 18 = 78 := by decide +kernel
private theorem cell17_19 : lineMax (fast m17 17) 17 19 = 77 := by decide +kernel
private theorem cell17_20 : lineMax (fast m17 17) 17 20 = 77 := by decide +kernel
private theorem cell17_21 : lineMax (fast m17 17) 17 21 = 74 := by decide +kernel
private theorem cell17_22 : lineMax (fast m17 17) 17 22 = 77 := by decide +kernel
private theorem cell17_23 : lineMax (fast m17 17) 17 23 = 55 := by decide +kernel
private theorem cell17_24 : lineMax (fast m17 17) 17 24 = 54 := by decide +kernel
private theorem cell17_25 : lineMax (fast m17 17) 17 25 = 48 := by decide +kernel
private theorem cell17_26 : lineMax (fast m17 17) 17 26 = 48 := by decide +kernel
private theorem cell17_27 : lineMax (fast m17 17) 17 27 = 44 := by decide +kernel
private theorem cell17_28 : lineMax (fast m17 17) 17 28 = 34 := by decide +kernel
private theorem cell17_29 : lineMax (fast m17 17) 17 29 = 27 := by decide +kernel
private theorem cell17_30 : lineMax (fast m17 17) 17 30 = 24 := by decide +kernel
private theorem cell17_31 : lineMax (fast m17 17) 17 31 = 18 := by decide +kernel
private theorem cell17_32 : lineMax (fast m17 17) 17 32 = 15 := by decide +kernel

theorem side17 : sidelobe m17 17 = 78 := by
  have h : maximum (lineMax (fast m17 17) 17) 0 = 0 := rfl
  have h := extendMax h cell17_0
  have h := extendMax h cell17_1
  have h := extendMax h cell17_2
  have h := extendMax h cell17_3
  have h := extendMax h cell17_4
  have h := extendMax h cell17_5
  have h := extendMax h cell17_6
  have h := extendMax h cell17_7
  have h := extendMax h cell17_8
  have h := extendMax h cell17_9
  have h := extendMax h cell17_10
  have h := extendMax h cell17_11
  have h := extendMax h cell17_12
  have h := extendMax h cell17_13
  have h := extendMax h cell17_14
  have h := extendMax h cell17_15
  have h := extendMax h cell17_16
  have h := extendMax h cell17_17
  have h := extendMax h cell17_18
  have h := extendMax h cell17_19
  have h := extendMax h cell17_20
  have h := extendMax h cell17_21
  have h := extendMax h cell17_22
  have h := extendMax h cell17_23
  have h := extendMax h cell17_24
  have h := extendMax h cell17_25
  have h := extendMax h cell17_26
  have h := extendMax h cell17_27
  have h := extendMax h cell17_28
  have h := extendMax h cell17_29
  have h := extendMax h cell17_30
  have h := extendMax h cell17_31
  have h := extendMax h cell17_32
  exact from_lines (n := 17) (m := m17) (s := 78) h

theorem check17 : square m17 17 ∧ peak m17 17 = 172 ∧
    sidelobe m17 17 = 78 ∧ Q m17 17 = 94 ∧ Q m17 17 > 84 := by
  exact conclude (n := 17) (m := m17) (p := 172) (s := 78) (d := 94)
    (R := fun q => q > 84)
    (by decide +kernel) side17 (by decide +kernel)

#print axioms check17

def m19 : List Nat :=
 [0b1111110111111111111,
  0b1010101100101001101,
  0b1110011010011100011,
  0b1001110001100011011,
  0b1101001110010011101,
  0b1011010101011100011,
  0b0110101001100101101,
  0b1100110010101010101,
  0b1010100110001110011,
  0b1001011001110000111,
  0b1101001101010111001,
  0b1010110001101001101,
  0b1110010110011001010,
  0b1010011010100110011,
  0b1001100110100110101,
  0b1101101000111001011,
  0b1100101101010010101,
  0b1011010011001101001,
  0b1111111111110111111]

private theorem cell19_0 : lineMax (fast m19 19) 19 0 = 17 := by decide +kernel
private theorem cell19_1 : lineMax (fast m19 19) 19 1 = 19 := by decide +kernel
private theorem cell19_2 : lineMax (fast m19 19) 19 2 = 24 := by decide +kernel
private theorem cell19_3 : lineMax (fast m19 19) 19 3 = 33 := by decide +kernel
private theorem cell19_4 : lineMax (fast m19 19) 19 4 = 39 := by decide +kernel
private theorem cell19_5 : lineMax (fast m19 19) 19 5 = 42 := by decide +kernel
private theorem cell19_6 : lineMax (fast m19 19) 19 6 = 52 := by decide +kernel
private theorem cell19_7 : lineMax (fast m19 19) 19 7 = 55 := by decide +kernel
private theorem cell19_8 : lineMax (fast m19 19) 19 8 = 65 := by decide +kernel
private theorem cell19_9 : lineMax (fast m19 19) 19 9 = 61 := by decide +kernel
private theorem cell19_10 : lineMax (fast m19 19) 19 10 = 72 := by decide +kernel
private theorem cell19_11 : lineMax (fast m19 19) 19 11 = 77 := by decide +kernel
private theorem cell19_12 : lineMax (fast m19 19) 19 12 = 91 := by decide +kernel
private theorem cell19_13 : lineMax (fast m19 19) 19 13 = 94 := by decide +kernel
private theorem cell19_14 : lineMax (fast m19 19) 19 14 = 95 := by decide +kernel
private theorem cell19_15 : lineMax (fast m19 19) 19 15 = 95 := by decide +kernel
private theorem cell19_16 : lineMax (fast m19 19) 19 16 = 95 := by decide +kernel
private theorem cell19_17 : lineMax (fast m19 19) 19 17 = 95 := by decide +kernel
private theorem cell19_18 : lineMax (fast m19 19) 19 18 = 95 := by decide +kernel
private theorem cell19_19 : lineMax (fast m19 19) 19 19 = 95 := by decide +kernel
private theorem cell19_20 : lineMax (fast m19 19) 19 20 = 95 := by decide +kernel
private theorem cell19_21 : lineMax (fast m19 19) 19 21 = 95 := by decide +kernel
private theorem cell19_22 : lineMax (fast m19 19) 19 22 = 95 := by decide +kernel
private theorem cell19_23 : lineMax (fast m19 19) 19 23 = 94 := by decide +kernel
private theorem cell19_24 : lineMax (fast m19 19) 19 24 = 91 := by decide +kernel
private theorem cell19_25 : lineMax (fast m19 19) 19 25 = 77 := by decide +kernel
private theorem cell19_26 : lineMax (fast m19 19) 19 26 = 72 := by decide +kernel
private theorem cell19_27 : lineMax (fast m19 19) 19 27 = 61 := by decide +kernel
private theorem cell19_28 : lineMax (fast m19 19) 19 28 = 65 := by decide +kernel
private theorem cell19_29 : lineMax (fast m19 19) 19 29 = 55 := by decide +kernel
private theorem cell19_30 : lineMax (fast m19 19) 19 30 = 52 := by decide +kernel
private theorem cell19_31 : lineMax (fast m19 19) 19 31 = 42 := by decide +kernel
private theorem cell19_32 : lineMax (fast m19 19) 19 32 = 39 := by decide +kernel
private theorem cell19_33 : lineMax (fast m19 19) 19 33 = 33 := by decide +kernel
private theorem cell19_34 : lineMax (fast m19 19) 19 34 = 24 := by decide +kernel
private theorem cell19_35 : lineMax (fast m19 19) 19 35 = 19 := by decide +kernel
private theorem cell19_36 : lineMax (fast m19 19) 19 36 = 17 := by decide +kernel

theorem side19 : sidelobe m19 19 = 95 := by
  have h : maximum (lineMax (fast m19 19) 19) 0 = 0 := rfl
  have h := extendMax h cell19_0
  have h := extendMax h cell19_1
  have h := extendMax h cell19_2
  have h := extendMax h cell19_3
  have h := extendMax h cell19_4
  have h := extendMax h cell19_5
  have h := extendMax h cell19_6
  have h := extendMax h cell19_7
  have h := extendMax h cell19_8
  have h := extendMax h cell19_9
  have h := extendMax h cell19_10
  have h := extendMax h cell19_11
  have h := extendMax h cell19_12
  have h := extendMax h cell19_13
  have h := extendMax h cell19_14
  have h := extendMax h cell19_15
  have h := extendMax h cell19_16
  have h := extendMax h cell19_17
  have h := extendMax h cell19_18
  have h := extendMax h cell19_19
  have h := extendMax h cell19_20
  have h := extendMax h cell19_21
  have h := extendMax h cell19_22
  have h := extendMax h cell19_23
  have h := extendMax h cell19_24
  have h := extendMax h cell19_25
  have h := extendMax h cell19_26
  have h := extendMax h cell19_27
  have h := extendMax h cell19_28
  have h := extendMax h cell19_29
  have h := extendMax h cell19_30
  have h := extendMax h cell19_31
  have h := extendMax h cell19_32
  have h := extendMax h cell19_33
  have h := extendMax h cell19_34
  have h := extendMax h cell19_35
  have h := extendMax h cell19_36
  exact from_lines (n := 19) (m := m19) (s := 95) h

theorem check19 : square m19 19 ∧ peak m19 19 = 211 ∧
    sidelobe m19 19 = 95 ∧ Q m19 19 = 116 ∧ Q m19 19 > 96 := by
  exact conclude (n := 19) (m := m19) (p := 211) (s := 95) (d := 116)
    (R := fun q => q > 96)
    (by decide +kernel) side19 (by decide +kernel)

#print axioms check19

end Marks
