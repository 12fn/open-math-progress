import SharedMass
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
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem half_tax (hr : 64≤r) (hl : 2*r≤w) (hb : w=rankBits n) :
    Mesh.tax r ≤ 2^bits n := by
  have h : r≤2^r := Nat.lt_two_pow_self.le
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left h r) (2^r)).trans
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : r*r≤2^(r-1) := by
    rw [← sq]; exact (Nat.le_mul_of_pos_left _ (by decide : 0<2^30)).trans (square_floor hr)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right (2^r) h₁).trans
  rw [← pow_add]
  apply le_trans _ (show 2^(w-1)≤bits n by rw [hb,rankBits,Nat.add_sub_cancel]; exact Nat.pow_log_le_self _ (Nat.succ_pos _).ne')
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem power_limit (g : LargeAt n w) (hd : D≤2*spanT n) :
    8*n+1+8*D^4+D ≤ 2^(3*bits n) := by
  have hl := g.linear
  have hw := g.wide
  have ha := hd.trans (top_half n)
  have h₁ : 8*D^4 ≤ 2^(3*bits n-2) := by
    apply (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left ha 4)).trans
    rw [← pow_mul,show (8:ℕ)=2^3 by decide,← pow_add,endB]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ := (Majority.precision n).trans
    (Nat.pow_le_pow_right (by decide) (by omega : bits n≤3*bits n-2))
  have h₃ := ha.trans (Nat.pow_le_pow_right (by decide)
    (show endB (bits n)≤3*bits n-2 by unfold endB;omega))
  have h₄ : 2^(3*bits n-2)*4=2^(3*bits n) := by
    rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  omega

def capExp (b w : ℕ) := (4*b)/(w/2)+1

theorem LargeAt.cap_tau (g : LargeAt n w) (hb : w=rankBits n) (hw : 128≤w)
    (hd : D≤2*spanT n) : TauCap n D (2^(capExp (bits n) w)) := by
  refine ⟨one_le_pow₀ (by norm_num),fun m hm => ?_⟩
  suffices m.divisors.card ≤ 2^capExp (bits n) w by unfold LogBound.tau;exact_mod_cast this
  have hr : 0<w/2 := by omega
  apply (Nat.pow_le_pow_iff_left hr.ne').mp
  apply (Mesh.tau_bound hr m).trans
  apply (Nat.mul_le_mul (half_tax (r:=w/2) (by omega) (by omega) hb)
    (hm.trans (power_limit g hd))).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show bits n+3*bits n=4*bits n by omega,mul_comm _ (w/2),capExp]
  exact (Nat.lt_mul_div_succ _ hr).le

end
end A262954.Window

