import D71
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def units (w m : ℕ) := pack w (fun _ => 1) m

theorem units_at (hw : 0 < w) (hj : j < m) : (units w m).testBit (w*j) = true := by
  simpa [units] using read_pack (fun _ => 1) hj hw

theorem units_only (hw : 0 < w) (h : (units w m).testBit i = true) :
    ∃ j < m, i = w*j := by
  by_cases hi : m ≤ i/w
  · rw [units,pack_end _ _ _ (by rw [mul_comm];exact (Nat.le_div_iff_mul_le hw).mp hi)] at h
    contradiction
  have he : i = w*(i/w)+i%w := (Nat.div_add_mod i w).symm
  have hh := read_pack (fun _ => 1) (lt_of_not_ge hi) (Nat.mod_lt i hw)
  rw [← he] at hh
  rw [units,hh,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow] at h
  have : 0 = i%w := of_decide_eq_true h
  exact ⟨_,lt_of_not_ge hi,by omega⟩

def Pins (w m s : ℕ) := ∀ i, s.testBit i = true → (units w m).testBit i = true

theorem pins_eq {s : ℕ} (hw : 0 < w) (hs : Pins w m s) :
    s = pack w (fun j => (s.testBit (w*j)).toNat) m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : m ≤ i/w
  · have hh : w*m ≤ i := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hw).mp hi
    rw [pack_end _ _ _ hh]
    exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion ((hs _ h).symm.trans (pack_end _ _ _ hh))
  have he : i = w*(i/w)+i%w := (Nat.div_add_mod i w).symm
  have hh := read_pack (fun j => (s.testBit (w*j)).toNat) (lt_of_not_ge hi) (Nat.mod_lt i hw)
  rw [← he] at hh
  rw [hh]
  by_cases h : i%w = 0
  · rw [h,add_zero] at he
    rw [h,← he]
    cases s.testBit i <;> decide
  · have hn : (units w m).testBit i = false := by
      unfold units
      have hc := read_pack (fun _ => 1) (lt_of_not_ge hi) (Nat.mod_lt i hw)
      rw [← he] at hc
      rw [hc,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow]
      simp [Ne.symm h]
    have hf : s.testBit i = false := Bool.eq_false_iff.mpr fun hh =>
      Bool.noConfusion ((hs _ hh).symm.trans hn)
    rw [hf]
    symm
    apply Nat.testBit_lt_two_pow
    have := Nat.lt_two_pow_self (n:=i%w)
    cases s.testBit (w*(i/w)) <;> simp; omega

end A239428.Batch
