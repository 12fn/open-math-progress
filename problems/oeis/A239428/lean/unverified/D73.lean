import D72
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


theorem expand_pack (hw : 0 < w) (f : ℕ → Bool) :
    expand w (pack w (fun j => (f j).toNat) m) =
      pack w (fun j => if f j then 2^w-1 else 0) m := by
  have h : 1 < 2^w := (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self
  unfold expand
  rw [Nat.shiftLeft_eq,← Nat.mul_sub_one]
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack_add,pack_add,add_mul,ih]
    cases f m
    · simp
    · simp only [Bool.toNat_true,if_true,Nat.and_self,Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt h,one_mul]
      rw [mul_comm (2^(w*m))]

theorem expand_bit {s : ℕ} (hj : j < m) (hk : k < w) (hs : Pins w m s) :
    (expand w s).testBit (w*j+k) = s.testBit (w*j) := by
  have hw : 0 < w := by omega
  conv_lhs => rw [pins_eq hw hs,expand_pack hw (fun j => s.testBit (w*j)),read_pack _ hj hk]
  cases s.testBit (w*j) <;> simp [hk]

theorem pins_mask (w m x : ℕ) : Pins w m (x &&& units w m) := by
  intro i hi
  rw [testBit_and,Bool.and_eq_true] at hi
  exact hi.2

theorem pins_xor {x y : ℕ} (hx : Pins w m x) (hy : Pins w m y) : Pins w m (x ^^^ y) := by
  intro i hi
  rw [testBit_xor] at hi
  cases h : x.testBit i
  · exact hy _ (by simpa [h] using hi)
  · exact hx _ h

theorem pins_and {x : ℕ} (y : ℕ) (hx : Pins w m x) : Pins w m (x &&& y) := by
  intro i hi
  rw [testBit_and,Bool.and_eq_true] at hi
  exact hx _ hi.1

end A239428.Batch
