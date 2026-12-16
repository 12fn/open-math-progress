import BoxFlag
import Numeric
namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

theorem base_bit (hl : L≤n) (hu : n<U) : (unitSum 7 U-unitSum 7 L).testBit (7*n) = true := by
  have he : unitSum 7 U-unitSum 7 L =
      encode 7 U (fun i => if i<L then 0 else 1) := by
    have hp := initial (by decide : 0<7) (hl.trans hu.le) 1
    have hk := initial (by decide : 0<7) (le_refl U) 1
    rw [one_mul] at hp hk
    rw [hk,hp,encode,encode,encode]
    symm
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)];split <;> simp
  rw [he,← zero_add (7*n),extract (by decide : 0<7) (by intro i;split <;> decide)
    U n,if_pos hu,if_neg hl.not_gt]
  rfl

theorem validated (hc : validate L U X A) (hl : L≤n) (hu : n<U) (hx : X<128) :
    2 ≤ (fiber X U A n).card := by
  obtain ⟨K,hk,he⟩ := compact_eq X U A
  unfold validate at hc
  have ht := congrArg (fun x : ℕ => x.testBit (7*n)) hc
  simp only [Nat.testBit_and,base_bit hl hu,Bool.and_true] at ht
  by_contra! hh
  have hd : coeff (series 7 fourth X (Nat.log 2 X+1)*present U A) n < 2 := by
    rw [he,coeff,digits (hu.trans_le hk) (fun i => (fiber_card X U A i).trans_lt hx)]
    exact hh
  rw [join6_low hd] at ht
  contradiction

theorem million100 (hn : 0<n) (hl : n≤100000000) : GoalAt n := by
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  exact fiber_good checksum100 (validated valid100 h (by omega) (by decide))

#print axioms A262954.Pack.million100

end
end A262954.Pack
