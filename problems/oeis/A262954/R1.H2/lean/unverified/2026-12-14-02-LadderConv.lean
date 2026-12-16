import Ladder

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}

theorem curvedSum_extend (f : AF) (hx : 0<X) (hn : X≤n) :
    curvedSum f X = ∑ d∈Icc 1 n, f d/d*ramp X d := by
  apply sum_subset (Icc_subset_Icc le_rfl hn)
  intro d hd h
  rw [mem_Icc] at hd h
  rw [ramp,rise_zero hx (show X≤d by omega)]
  ring

theorem Ladder.conv (w : Ladder X A B Y) (f : AF) :
    bendSum f X A B Y = ∑ e∈Icc 1 X,(f*plus) e/e*knot X A B Y e := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  have hb' := w.mid.trans w.hi
  have hy' := w.lo.trans hb'
  have h : bendSum f X A B Y =
      curvedSum f X-curvedSum f A-curvedSum f B+curvedSum f Y := by
    rw [bendSum,curvedSum_extend f hx le_rfl,curvedSum_extend f ha w.hi,
      curvedSum_extend f hb hb',curvedSum_extend f w.pos hy',
      ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold bend;ring
  rw [h,curved_conv,curved_extend f w.hi,curved_extend f hb',curved_extend f hy',
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold knot;ring

def bulk (f : AF) (B A : ℕ) := ∑ e∈Icc B A, (f*plus) e/e

theorem Ladder.gain (w : Ladder X A B Y) (hf : ∀ d,0≤(f*plus) d) :
    2/3*(log X-log A)*bulk f B A - 160*avg (f*plus) X ≤ bendSum f X A B Y := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  have hs : Icc B A ⊆ Icc 1 X := Icc_subset_Icc hb w.hi
  rw [w.conv,sub_le_iff_le_add,bulk,mul_sum,avg,mul_sum,← sum_add_distrib]
  apply le_trans (b:=∑ e∈Icc 1 X, (f*plus) e/e * (2/3*tent X A B Y e))
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun e he _ =>
      mul_nonneg (div_nonneg (hf _) (by positivity)) (mul_nonneg (by norm_num)
        (w.tent_nn (mem_Icc.mp he).1))))
    apply sum_le_sum
    intro e he
    rw [w.peak (mem_Icc.mp he).1 (mem_Icc.mp he).2,mul_comm]
  apply sum_le_sum
  intro e he
  have h := (mem_Icc.mp he).1
  have h₁ := mul_le_mul_of_nonneg_right (avg_sign_low hx) (w.tent_nn h)
  have h₂ := (abs_le.mp (w.knot_bound h)).1
  rw [mul_comm 160,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (div_nonneg (hf _) (by positivity))

end
end A262954.LogMean

