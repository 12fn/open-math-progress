import BareLight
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

theorem blocked_even (he : e%2≠1) (n : ℕ) : blocked n e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have ht := ((mem_filter.mp hx).2).of_dvd (by omega : 2∣e)
  unfold Nat.ModEq at ht
  omega

theorem rootCharge_sum (R n : ℕ) : ∑ q ∈ Icc 1 R, rootCharge n q ≤ R*bareLight n R := by
  have he := Arc.hyp_sum R (fun e _ => ((blocked n e).card:ℝ))
  rw [bareLight,show MainWeight.roughSet 2 R=(Icc 1 R).filter (fun d => d%2=1) by
    ext d; rw [Wide.odd_mem,mem_filter,mem_Icc];omega,sum_filter,mul_sum]
  unfold rootCharge
  rw [he]
  refine sum_le_sum fun e hh => ?_
  have hp := (mem_Icc.mp hh).1
  by_cases ho : e%2=1
  · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,if_pos ho,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_right_comm]
    exact_mod_cast Nat.mul_le_mul_right (blocked n e).card (Nat.div_mul_le_self R e)
  simp [ho,blocked_even ho]

theorem segment_tight (hn : 2*H^4≤n) (hH : 0<H) (hq : 0<q) (hd : (8*n).sqrt ≤ D) :
    |(∑ x ∈ range H, Arc.segment n q x) - (∑ x ∈ range H,trace n q x)*series D| ≤ 2*q/H := by
  rw [sum_mul,← sum_sub_distrib]
  apply le_trans (b:=(H:ℝ)*(2*(q:ℝ)/H^2))
  · apply Local.abs_range
    intro i hi
    rw [Arc.segment,← mul_sub,abs_mul,abs_sub_comm]
    have hd' : cut n i / q ≤ D := (Nat.div_le_self ..).trans
      ((Nat.sqrt_le_sqrt (by omega : 8*(n-i^4) ≤ 8*n)).trans hd)
    apply le_trans (mul_le_mul (Arc.trace_abs _ _ _) (series_diff hd') (abs_nonneg _) zero_le_one)
    rw [one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : H^2 ≤ cut n i := by
      rw [Arc.cut,Nat.le_sqrt',← pow_mul]
      have := Nat.pow_le_pow_left hi.le 4
      change H^4 ≤ _
      omega
    have h : (H:ℝ)^2 < q*(↑(cut n i / q:ℕ) + (1:ℝ)) :=
      by exact_mod_cast hc.trans_lt (Nat.lt_mul_div_succ _ hq)
    linarith
  exact le_of_eq (by field_simp)

end
end A262954.Window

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

theorem segment_price (hn : 2*H^4≤n) (hH : 0<H) (hq : 0<q) (hr : q≤H)
    (hd : (8*n).sqrt ≤ D) :
    H*stepB n q*series D-(2+4*rootCharge n q) ≤ ∑ x ∈ range H, Arc.segment n q x := by
  have ht := mul_le_mul (trace_tight hq H n) (series_abs D) (abs_nonneg _)
    (mul_nonneg (by norm_num) (rootCharge_nn n q))
  rw [← abs_mul,sub_mul] at ht
  have he : 2*(q:ℝ)/H ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    gcongr
  linarith only [(abs_le.mp ht).1,(abs_le.mp (segment_tight hn hH hq hd)).1,he]

theorem part_price (hn : 2*H^4≤n) (hH : 0<H) (hr : R≤H)
    (hd : (8*n).sqrt ≤ D) :
    H*(∑ q ∈ Icc 1 R,stepB n q)*series D - R*(2+4*bareLight n R) ≤
      Arc.part H n (Icc 1 R) := by
  have hh := sum_le_sum (s:=Icc 1 R) fun q h =>
    segment_price hn hH (mem_Icc.mp h).1 ((mem_Icc.mp h).2.trans hr) hd
  rw [sum_sub_distrib,← sum_mul,← mul_sum,sum_add_distrib,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,← mul_sum] at hh
  apply le_trans _ hh
  linarith only [rootCharge_sum R n]

theorem need_tail (hn : 40000000<n) (hf : ¬GoalAt n) (hs : shallow n (2*spanT n))
    (hh : 2*H^4≤n) (hr : R≤H) (hx : R≤2*spanT n) (hy : R≤D) (hd : (8*n).sqrt ≤ D)
    (hu : 0≤u) (hl : 4*u ≤ ∑ q ∈ Icc 1 R,stepB n q)
    (hc : R*(2+4*reducedCost n)+5/2 ≤ H*u) (hH : 0<H) :
    Arc.part H n (Ioc R D) ≤ -(H*u) := by
  have hp : 1≤D := (Nat.le_sqrt'.mpr (by omega : 1^2≤8*n)).trans hd
  have hs' := Arc.part_bound hf (by omega : H^4≤n) hd
  have he : Icc 1 D = Icc 1 R ∪ Ioc R D := by
    ext q
    simp only [mem_Icc,mem_union,mem_Ioc];omega
  have h₀ : Disjoint (Icc 1 R) (Ioc R D) := by
    exact disjoint_left.mpr fun x h h' => (mem_Ioc.mp h').1.not_ge (mem_Icc.mp h).2
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul hl (series_pos hp) (by norm_num)
    ((by positivity : 0≤4*u).trans hl)) (Nat.cast_nonneg (α:=ℝ) H)
  have hw := mul_le_mul_of_nonneg_left (bare_cost hn hs hx) (Nat.cast_nonneg (α:=ℝ) R)
  have ht := part_price hh hH hr hd
  rw [he,Arc.part,sum_union h₀] at hs'
  unfold Arc.part at ht ⊢
  linarith only [hv,hw,hs',ht,hc]

end
end A262954.Window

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

def invU (w : ℕ) := 2^1024*w^2
def costU (w : ℕ) := 2^60*w^14*(2^w)^4
def spend (w : ℕ) := 16*costU w*invU w
def horiz (b : ℕ) := 2^(b/4-2)
def startQ (b w : ℕ) := horiz b / spend w
def endQ (b : ℕ) := 2^endB b

theorem invU_pos (hw : 64≤w) : 0 < invU w := by
  have : 0<w := by omega
  unfold invU;positivity
theorem costU_pos (hw : 64≤w) : 0<costU w := by
  have : 0<w := by omega
  unfold costU;positivity
theorem spend_pos (hw : 64≤w) : 0<spend w :=
  Nat.mul_pos (Nat.mul_pos (by decide) (costU_pos hw)) (invU_pos hw)

theorem invU_le (hw : 64≤w) : 1/(invU w:ℝ) ≤ scaleUp w := by
  have h₀ : 0<w := by omega
  have hv : (1:ℝ)<zone w := by
    exact_mod_cast (Nat.le_self_pow (by omega : 65536*w≠0) 2 : 1<zone w)
  have hl : Real.log (zone w) ≤ 2^16*w := by
    rw [zone,Nat.cast_pow,Real.log_pow]
    push_cast
    have h := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show (0:ℝ)≤65536*w by positivity)
    linarith
  have hh := Real.log_le_log (Real.log_pos hv) hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  have hz := invU_pos hw
  rw [scaleUp,seed,le_div_iff₀ (by norm_num),← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by norm_num),Real.log_div (by norm_num) (by positivity),
    Real.log_one,invU,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  push_cast at hh ⊢
  linarith only [hh,Real.log_two_gt_d9,Real.log_two_lt_d9,
    Real.log_nonneg (show (1:ℝ)≤w by exact_mod_cast h₀)]

theorem costU_le (g : LargeAt n w) (hw : rankBits n = w) : reducedCost n ≤ costU w := by
  have ht := g.wide
  have hv : 4*Nat.log 2 (bits n)+54 ≤ 5*w := by unfold rankBits at hw;omega
  have hs : bits n+2 ≤ 2*2^w := by have := g.high;have := g.linear;omega
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hv 14) (Nat.pow_le_pow_left hs 4)
  rw [reducedCost,costU]
  suffices h : (4*Nat.log 2 (bits n)+54)^14*(bits n+2)^4 ≤ 2^60*w^14*(2^w)^4 by
    exact_mod_cast h
  rw [mul_pow 5,mul_pow 2  _ 4] at hh
  exact hh.trans (by
    rw [← mul_assoc,mul_right_comm (5^14)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end
end A262954.Window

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

theorem spend_le (w : ℕ) : spend w ≤ 2^(1088+20*w) := by
  have ht := (Nat.lt_two_pow_self (n:=w)).le
  unfold spend costU invU
  apply le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left ht 14)))) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)))
  rw [show (16:ℕ)=2^4 by decide]
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem LargeAt.qfloor (g : LargeAt n w) : (Window.zone w)^(400*w) ≤ startQ (bits n) w := by
  rw [startQ,Nat.le_div_iff_mul_le (spend_pos g.wide)]
  apply (Nat.mul_le_mul_left _ (spend_le w)).trans
  rw [Window.zone,← pow_mul,← pow_add,horiz]
  apply Nat.pow_le_pow_right (by decide)
  have hw := g.wide
  have hh : 4*(65536*w*(400*w)+(1088+20*w)+2) ≤ bits n := by
    have h := g.low
    nlinarith
  omega

theorem LargeAt.qzone (g : LargeAt n w) : Window.zone w ≤ startQ (bits n) w :=
  (Nat.le_self_pow (by have := g.wide;omega : 400*w≠0) _).trans g.qfloor

theorem LargeAt.horiz_size (g : LargeAt n w) : 2*(horiz (bits n))^4 ≤ n := by
  have hl := g.linear
  have hw := g.wide
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<32)
  apply le_trans _ g.lower
  rw [horiz,← pow_mul,← pow_succ',show (32:ℕ)=2^5 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem LargeAt.horiz_top (g : LargeAt n w) : horiz (bits n) ≤ endQ (bits n) :=
  Nat.pow_le_pow_right (by decide) (by unfold endB;omega)

theorem LargeAt.horiz_span (g : LargeAt n w) : horiz (bits n) ≤ 2*spanT n := by
  let H := horiz (bits n)
  have h : H^2≤H^4 := Nat.pow_le_pow_right (by unfold H horiz;positivity) (by decide)
  have h' : H ≤ (8*n+1).sqrt := by
    rw [Nat.le_sqrt']
    have : 2*H^4≤n := g.horiz_size
    omega
  unfold spanT
  change H ≤ _
  omega

theorem LargeAt.full (g : LargeAt n w) :
    5*invU w ≤ horiz (bits n) ∧
    horiz (bits n) ≤ 2 * startQ (bits n) w * spend w := by
  have hp := spend_pos g.wide
  have ht : 1 ≤ startQ (bits n) w := (le_trans (by decide : 1≤2) g.zone).trans g.qzone
  have hd : 1*spend w≤horiz (bits n) := (Nat.le_div_iff_mul_le hp).mp ht
  have hc := costU_pos g.wide
  rw [one_mul] at hd
  refine ⟨(Nat.mul_le_mul_right _ (by omega : 5≤16*costU w)).trans hd,?_⟩
  have hh := Nat.lt_mul_div_succ (horiz (bits n)) hp
  rw [mul_comm _ (spend w)]
  exact hh.le.trans (Nat.mul_le_mul_left _ (by unfold startQ at *;omega))

end
end A262954.Window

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
