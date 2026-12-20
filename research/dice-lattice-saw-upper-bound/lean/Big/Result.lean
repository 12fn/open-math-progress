import Limit
import Big.Check0
import Big.Check1
import Big.Check2
import Big.Check3
import Big.Check4
import Big.Check5
import Big.Check6
import Big.Check7
import Big.Check8
import Big.Check9
import Big.Check10
import Big.Check11
import Big.Check12
import Big.Check13
import Big.Check14
import Big.Check15
import Big.Check16
import Big.Check17
import Big.Check18
import Big.Check19
import Big.Check20
import Big.Check21
import Big.Check22
import Big.Check23
import Big.Check24
import Big.Check25
import Big.Check26
import Big.Check27
import Big.Check28
import Big.Check29
import Big.Check30
import Big.Check31
namespace Dice.Big

theorem whole : Seg 0 48000 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg s0 s1) (joinSeg s2 s3)) (joinSeg (joinSeg s4 s5) (joinSeg s6 s7))) (joinSeg (joinSeg (joinSeg s8 s9) (joinSeg s10 s11)) (joinSeg (joinSeg s12 s13) (joinSeg s14 s15)))) (joinSeg (joinSeg (joinSeg (joinSeg s16 s17) (joinSeg s18 s19)) (joinSeg (joinSeg s20 s21) (joinSeg s22 s23))) (joinSeg (joinSeg (joinSeg s24 s25) (joinSeg s26 s27)) (joinSeg (joinSeg s28 s29) (joinSeg s30 s31)))))
theorem certified : Correct table 48000 p q := by
  exact ⟨by decide, by decide +kernel, fun i hi => whole i (Nat.zero_le _) hi⟩

theorem dice_upper : mu < (2794375 : ℝ) / 1000000 := by
  apply mu_lt certified (by decide +kernel) (by decide +kernel) (by norm_num)
  norm_num [p,q]

theorem target : mu < (2801160 : ℝ) / 1000000 :=
  dice_upper.trans (by norm_num)

#print axioms connective_limit
#print axioms dice_upper
#print axioms target
end Dice.Big
