import D82
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


open Finset

theorem units_formula (hw : 0 < w) :
    units w m = (2^(w*m)-1)/(2^w-1) := by
  have h : 1 < 2^w := (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self
  have he : units w m*(2^w-1)+1 = 2^(w*m) := by
    induction m with
    | zero => simp [units,pack]
    | succ m ih =>
      unfold units at ih ⊢
      rw [pack_add,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h,one_mul,
        Nat.mul_succ,pow_add,add_mul,Nat.mul_sub_one (2^(w*m))]
      have hh : 2^(w*m) ≤ 2^(w*m)*2^w := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [← he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

theorem pack_count (hw : 0 < w) (f : ℕ → Bool) :
    pack w (fun j => (f j).toNat) m ≡
      ((range m).filter (fun j => f j)).card [MOD 2^w-1] := by
  have h : 1 < 2^w := (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self
  induction m with
  | zero => simp [pack,Nat.ModEq]
  | succ m ih =>
    have he : 2^(w*m) ≡ 1 [MOD 2^w-1] := by
      have ht : (2:ℕ)^w ≡ 1 [MOD 2^w-1] := by
        symm
        exact (Nat.modEq_iff_dvd' h.le).mpr (dvd_refl _)
      rw [pow_mul]
      simpa using Nat.ModEq.pow m ht
    rw [pack_add,range_add_one,filter_insert]
    cases f m
    · simpa using ih
    · simp only [Bool.toNat_true,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h,
        one_mul,if_true,card_insert_of_notMem (show m ∉ (range m).filter (fun j => f j) by simp)]
      exact ih.add he

def strip (m s r : ℕ) := ((s >>> r) &&& ((2^(32*m)-1)/(2^32-1))) % (2^32-1)

theorem strip_le (m s r : ℕ) :
    strip m s r ≤ ((range m).filter (fun j => s.testBit (32*j+r))).card := by
  let x := read 32 m s r
  have he := pins_eq (by decide : 0<32) (show Pins 32 m x from pins_mask _ _ _)
  have h : x ≡ ((range m).filter (fun j => s.testBit (32*j+r))).card [MOD 2^32-1] := by
    conv_lhs => rw [he]
    have hh := pack_count (m:=m) (by decide : 0<32) (fun j => x.testBit (32*j))
    refine hh.trans ?_
    unfold Nat.ModEq
    apply congrArg (fun z : ℕ => z % (2^32-1))
    congr 1
    apply filter_congr
    intro j hj
    rw [show x.testBit (32*j) = _ from read_bit s r (by decide : 0 < 32) (mem_range.mp hj)]
  unfold strip
  rw [← units_formula (by decide : 0 < 32)]
  exact le_trans (le_of_eq h) (Nat.mod_le ..)

end A239428.Batch
