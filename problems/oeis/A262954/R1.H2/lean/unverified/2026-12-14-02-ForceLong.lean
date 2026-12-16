import RatesSize
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem cheap (hE : 0<E) (hc : 0<C) (he : 5*E≤H) (hr : R*(16*C*E)≤H) (hx : u≤C) :
    R*(2+4*u)+5/2 ≤ (H:ℝ)*(1/E) := by
  have h₀ : 5*(E:ℝ) ≤ H := by exact_mod_cast he
  have h₁ : (R:ℝ)*(16*C*E) ≤ H := by exact_mod_cast hr
  have h₂ : 2+4*u≤8*(C:ℝ) := by linarith only [hx,show (1:ℝ)≤C by exact_mod_cast hc]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₂ (show 0≤(R:ℝ)*E by positivity)]

def longSum (b w n : ℕ) := Arc.part (horiz b) n (Ioc (startQ b w) (endQ b))

theorem force_long (g : LargeAt n w) (hw : rankBits n = w)
    (hf : ¬GoalAt n) (hs : shallow n (2*spanT n))
    (hc : calm n (zone w) (endQ (bits n)) (slack w)) :
    longSum (bits n) w n ≤ -(horiz (bits n)*(1/(invU w:ℝ))) := by
  have hr : startQ (bits n) w ≤ horiz (bits n) := Nat.div_le_self _ _
  have hh := hr.trans g.horiz_span
  have hy := hr.trans g.horiz_top
  have hd : (8*n).sqrt ≤ endQ (bits n) :=
    (Nat.sqrt_le_sqrt (by omega : 8*n≤8*n+1)).trans (by
      have he := top_half n
      unfold spanT at he
      exact le_trans (by omega) he)
  have hk : startQ (bits n) w ≤ 2^(bits n+1) := hh.trans g.top
  have hz : shallow n (startQ (bits n) w) := fun p hp h => hs p hp (h.trans hh)
  have hl := hc.sharp_floor hz g.zone g.qzone hy hk g.qfloor g.budget
  exact need_tail g.big hf hs g.horiz_size hr hh hy hd (div_nonneg zero_le_one (Nat.cast_nonneg _))
    ((mul_le_mul_of_nonneg_left (invU_le g.wide) (by norm_num)).trans hl)
    (cheap (invU_pos g.wide) (costU_pos g.wide) g.full.1
      (Nat.div_mul_le_self (horiz (bits n)) (spend w)) (costU_le g hw))
    (by unfold horiz; positivity)

theorem force_or_flag (g : LargeAt n w) (hw : rankBits n = w)
    (hf : ¬GoalAt n) (hs : shallow n (2*spanT n)) :
    n ∈ flaggedAll (bits n) w ∨
      longSum (bits n) w n ≤ -(horiz (bits n)*(1/(invU w:ℝ))) := by
  have hn : n<2^bits n := by have := Majority.precision n;omega
  exact or_iff_not_imp_left.mpr fun h => force_long g hw hf hs
    (calm_outside g.wide g.linear g.high hn h)

end
end A262954.Window
