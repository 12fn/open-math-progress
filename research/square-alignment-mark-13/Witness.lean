import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Order.Basic

-- The finite checking definitions and lemmas are from base/lean/Marks.lean.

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

def mark : List Nat :=
 [0b1111101111111,
  0b1001010101001,
  0b1100111001101,
  0b1011000110011,
  0b1010101010110,
  0b1100110100101,
  0b0111001011001,
  0b1001011001101,
  0b1010100110011,
  0b1110010100110,
  0b1001110010101,
  0b1101001011001,
  0b1110111101111]

private theorem line0 : lineMax (fast mark 13) 13 0 = 10 := by decide +kernel
private theorem line1 : lineMax (fast mark 13) 13 1 = 12 := by decide +kernel
private theorem line2 : lineMax (fast mark 13) 13 2 = 18 := by decide +kernel
private theorem line3 : lineMax (fast mark 13) 13 3 = 20 := by decide +kernel
private theorem line4 : lineMax (fast mark 13) 13 4 = 25 := by decide +kernel
private theorem line5 : lineMax (fast mark 13) 13 5 = 27 := by decide +kernel
private theorem line6 : lineMax (fast mark 13) 13 6 = 31 := by decide +kernel
private theorem line7 : lineMax (fast mark 13) 13 7 = 42 := by decide +kernel
private theorem line8 : lineMax (fast mark 13) 13 8 = 42 := by decide +kernel
private theorem line9 : lineMax (fast mark 13) 13 9 = 42 := by decide +kernel
private theorem line10 : lineMax (fast mark 13) 13 10 = 42 := by decide +kernel
private theorem line11 : lineMax (fast mark 13) 13 11 = 42 := by decide +kernel
private theorem line12 : lineMax (fast mark 13) 13 12 = 42 := by decide +kernel
private theorem line13 : lineMax (fast mark 13) 13 13 = 42 := by decide +kernel
private theorem line14 : lineMax (fast mark 13) 13 14 = 42 := by decide +kernel
private theorem line15 : lineMax (fast mark 13) 13 15 = 42 := by decide +kernel
private theorem line16 : lineMax (fast mark 13) 13 16 = 42 := by decide +kernel
private theorem line17 : lineMax (fast mark 13) 13 17 = 42 := by decide +kernel
private theorem line18 : lineMax (fast mark 13) 13 18 = 31 := by decide +kernel
private theorem line19 : lineMax (fast mark 13) 13 19 = 27 := by decide +kernel
private theorem line20 : lineMax (fast mark 13) 13 20 = 25 := by decide +kernel
private theorem line21 : lineMax (fast mark 13) 13 21 = 20 := by decide +kernel
private theorem line22 : lineMax (fast mark 13) 13 22 = 18 := by decide +kernel
private theorem line23 : lineMax (fast mark 13) 13 23 = 12 := by decide +kernel
private theorem line24 : lineMax (fast mark 13) 13 24 = 10 := by decide +kernel

theorem worst : sidelobe mark 13 = 42 := by
  have h : maximum (lineMax (fast mark 13) 13) 0 = 0 := rfl
  have h := extendMax h line0
  have h := extendMax h line1
  have h := extendMax h line2
  have h := extendMax h line3
  have h := extendMax h line4
  have h := extendMax h line5
  have h := extendMax h line6
  have h := extendMax h line7
  have h := extendMax h line8
  have h := extendMax h line9
  have h := extendMax h line10
  have h := extendMax h line11
  have h := extendMax h line12
  have h := extendMax h line13
  have h := extendMax h line14
  have h := extendMax h line15
  have h := extendMax h line16
  have h := extendMax h line17
  have h := extendMax h line18
  have h := extendMax h line19
  have h := extendMax h line20
  have h := extendMax h line21
  have h := extendMax h line22
  have h := extendMax h line23
  have h := extendMax h line24
  exact from_lines (n := 13) (m := mark) (s := 42) h

theorem check58 : square mark 13 ∧ peak mark 13 = 100 ∧
    sidelobe mark 13 = 42 ∧ Q mark 13 = 58 := by
  have h := conclude (n := 13) (m := mark) (p := 100) (s := 42) (d := 58)
    (R := fun _ => True) (by decide +kernel) worst (by decide +kernel)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

#print axioms check58

/- Relate the finite test to every signed shift of the zero-extended mark. -/
def value (m : List Nat) (i j : ℤ) : ℕ :=
  if i < 0 ∨ j < 0 then 0 else pix m 13 i.toNat j.toNat

def overlap (m : List Nat) (u v : ℤ) : ℕ :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
    pix m 13 i j * value m ((i:ℤ)+u) ((j:ℤ)+v)

theorem total_eq (f : ℕ → ℕ) (k : ℕ) :
    total f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, ih, Finset.sum_range_succ]

theorem overlap_eq (m : List Nat) (u v : ℤ) (hu : -12 ≤ u) (hv : -12 ≤ v) :
    overlap m u v = corr m 13 (u+12).toNat (v+12).toNat := by
  unfold overlap corr
  simp only [total_eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold value
  split
  · rw [if_pos (by omega)]
    simp
  · rw [if_neg (by omega)]
    rw [show ((i:ℤ)+u).toNat = i+(u+12).toNat-(13-1) by omega,
        show ((j:ℤ)+v).toNat = j+(v+12).toNat-(13-1) by omega]

theorem entry_le_maximum (f : ℕ → ℕ) {k i : ℕ} (hi : i < k) :
    f i ≤ maximum f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [maximum]
    by_cases h : i = k
    · subst i
      exact Nat.le_max_right _ _
    exact le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem bounded (m : List Nat) (u v : ℤ) (h : u ≠ 0 ∨ v ≠ 0) :
    overlap m u v ≤ sidelobe m 13 := by
  by_cases hr : -12 ≤ u ∧ u ≤ 12 ∧ -12 ≤ v ∧ v ≤ 12
  · rw [overlap_eq m u v hr.1 hr.2.2.1]
    unfold sidelobe side
    refine le_trans ?_ (entry_le_maximum _ (i := (u+12).toNat) (by omega))
    unfold lineMax
    have h' : ¬ ((u+12).toNat = 13-1 ∧ (v+12).toNat = 13-1) := by omega
    have h'' := entry_le_maximum (fun j =>
      if (u+12).toNat == 13-1 && j == 13-1 then 0
      else corr m 13 (u+12).toNat j) (k := 13+13-1) (i := (v+12).toNat) (by omega)
    rw [if_neg (by simpa using h')] at h''
    exact h''
  · have hz : overlap m u v = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hi hj
      unfold value
      split
      · simp
      · rw [padding m 13 ((i:ℤ)+u).toNat ((j:ℤ)+v).toNat (by omega), Nat.mul_zero]
    rw [hz]
    exact Nat.zero_le _

theorem integer_shifts : overlap mark 0 0 = 100 ∧
    (∀ u v : ℤ, u ≠ 0 ∨ v ≠ 0 → overlap mark u v ≤ 42) ∧
    overlap mark 0 1 = 42 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [overlap_eq _ _ _ (by decide) (by decide)]
    exact check58.2.1
  · intro u v h
    exact le_trans (bounded mark u v h) (le_of_eq worst)
  · rw [overlap_eq _ _ _ (by decide) (by decide), corr_eq]
    decide +kernel

#print axioms integer_shifts
end Marks
