import CapExponent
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

theorem LargeAt.fee_scale (g : LargeAt n w) (hd : D≤2*spanT n) (s : ℕ) :
    commonFee n D (bits n+2) (2^s) ≤ 2^(32*w+7*s) := by
  have hw := g.wide
  have hb := g.high
  have hp : 0<2^w := by positivity
  have hr : rev (8*n+1) ≤ (2:ℝ)^(w+6) := by
    apply (rev_bound n).trans
    have he : 4*Nat.log 2 (bits n)+54 ≤ 2^(w+6) := by
      rw [pow_add]; have := Nat.log_le_self 2 (bits n);omega
    exact_mod_cast he
  have hh : har D ≤ (2:ℝ)^(w+2) := by
    apply ((har_mono (hd.trans g.top)).trans (har_pow _)).trans
    have he : bits n+1+1≤2^(w+2) := by rw [pow_add];omega
    exact_mod_cast he
  have hk : (↑(bits n+2:ℕ):ℝ)+3 ≤ (2:ℝ)^(w+3) := by
    have he : bits n+2+3≤2^(w+3) := by rw [pow_add];omega
    exact_mod_cast he
  have h₀ := rev_nn (8*n+1)
  have h₁ := har_nn D
  unfold commonFee logPrice
  apply le_trans (b:=16*((2^(w+6):ℝ)^14*(2^(w+2))^4)*2^(w+2)*(2^s)^7*2^(w+3))
  · gcongr
  rw [show (16:ℝ)=2^4 by norm_num,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,
    ← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def smallG (b w : ℕ) := 2^(128*w+15*capExp b w)

theorem smallG_pos (b w : ℕ) : 0<smallG b w := by unfold smallG;positivity

theorem LargeAt.smallG_le (g : LargeAt n w) (hw : 512≤w) :
    2*smallG (bits n) w ≤ windowAt n w := by
  have h := g.linear
  have hs : capExp (bits n) w ≤ 4*bits n/256+1 := by
    unfold capExp
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by decide)) _
  apply le_trans _ g.width_min
  rw [smallG,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem LargeAt.room (g : LargeAt n w) (hd : D≤2*spanT n) :
    D<2^(bits n+2)*windowAt n w := by
  have h : 0<windowAt n w := (by positivity : 0<2^(bits n/4-4*w)).trans_le g.width_min
  exact (hd.trans g.top).trans_lt ((Nat.pow_lt_pow_right (by decide : 1<2)
    (show bits n+1<bits n+2 by omega)).trans_le (Nat.le_mul_of_pos_right _ h))

end
end A262954.Window

