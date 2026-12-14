import D70
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def pack (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => pack w f j ||| ((f j &&& (2^w-1)) <<< (w*j))

def expand (w s : ℕ) := (s <<< w) - s

theorem pack_end (w : ℕ) (f : ℕ → ℕ) (m : ℕ) (hi : w*m ≤ i) :
    (pack w f m).testBit i = false := by
  induction m with
  | zero => simp [pack]
  | succ j ih =>
    rw [Nat.mul_succ] at hi
    simp [pack,ih (by omega),show ¬i-w*j < w by omega]

theorem read_pack (f : ℕ → ℕ) (hj : j < m) (hk : k < w) :
    (pack w f m).testBit (w*j+k) = (f j).testBit k := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · rw [pack,testBit_or,pack_end _ _ _ (by omega)]
      simp [hk]
    · have h := Nat.mul_le_mul_left w hl
      rw [Nat.mul_succ] at h
      simp [pack,ih hl,show ¬w*j+k ≥ w*n by omega]

theorem pack_add (w : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    pack w f (j+1) = pack w f j + (f j &&& (2^w-1)) * 2^(w*j) := by
  have h : pack w f j < 2^(w*j) :=
    Nat.lt_pow_two_of_testBit _ fun _ hi => pack_end w f j hi
  rw [pack,Nat.shiftLeft_eq,add_comm,mul_comm, Nat.two_pow_add_eq_or_of_lt h, Nat.or_comm]

end A239428.Batch
