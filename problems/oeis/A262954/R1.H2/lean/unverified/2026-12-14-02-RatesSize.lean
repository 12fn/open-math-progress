import Rates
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

theorem spend_le (w : ℕ) : spend w ≤ 2^(1088+24*w) := by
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
  have hh : 4*(65536*w*(400*w)+(1088+24*w)+2) ≤ bits n := by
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
