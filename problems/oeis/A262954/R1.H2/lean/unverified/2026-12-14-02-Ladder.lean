import CurveBound

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
structure Ladder (X A B Y : ℕ) : Prop where
  pos : 0<Y
  lo : Y≤B
  mid : B≤A
  hi : A≤X
  eq : X*Y=A*B

def tent (X A B Y e : ℕ) := rise X e-rise A e-rise B e+rise Y e
def bend (X A B Y d : ℕ) := ramp X d-ramp A d-ramp B d+ramp Y d
def knot (X A B Y e : ℕ) := curved X e-curved A e-curved B e+curved Y e
def bendSum (f : AF) (X A B Y : ℕ) :=
    ∑ d∈Icc 1 X, f d/d * bend X A B Y d

theorem Ladder.logs (w : Ladder X A B Y) :
    log X + log Y = log A + log B := by
  have hy := w.pos
  have hb := hy.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) (by positivity),
    ← Nat.cast_mul,← Nat.cast_mul,w.eq]

theorem rise_exact (he : 0<e) (hl : e≤X) : rise X e=log X-log e := by
  exact max_eq_left (sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr hl)))

theorem Ladder.peak (w : Ladder X A B Y) (hl : B≤e) (hr : e≤A) :
    tent X A B Y e=log X-log A := by
  have hb := w.pos.trans_le w.lo
  have he := hb.trans_le hl
  rw [tent,rise_exact he (hr.trans w.hi),rise_exact he hr,rise_zero hb hl,
    rise_zero w.pos (w.lo.trans hl)]
  ring

theorem Ladder.tent_nn (w : Ladder X A B Y) (he : 0<e) :
    0≤tent X A B Y e := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  rcases le_total e B with h|h
  · rw [tent,rise_exact he (h.trans (w.mid.trans w.hi)),rise_exact he (h.trans w.mid),
      rise_exact he h]
    linarith only [w.logs,show log Y-log e ≤ rise Y e from le_max_left ..]
  rcases le_total e A with h'|h'
  · rw [w.peak h h']
    exact sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr w.hi))
  rw [tent,rise_zero ha h',rise_zero hb h,rise_zero w.pos (w.lo.trans h),
    sub_zero,sub_zero,add_zero]
  exact le_max_right ..

theorem Ladder.knot_bound (w : Ladder X A B Y) (he : 0<e) :
    |knot X A B Y e - avg signOdd X*tent X A B Y e| ≤ 160 := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  unfold knot tent
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (curved_bound hx he le_rfl),
    abs_le.mp (curved_bound ha he w.hi),abs_le.mp (curved_bound hb he (w.mid.trans w.hi)),
    abs_le.mp (curved_bound w.pos he (w.lo.trans (w.mid.trans w.hi)))]

end
end A262954.LogMean

