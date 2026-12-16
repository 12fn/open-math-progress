import CorrFrame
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
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}

def surviving (n D W G : ℕ) (t : ℝ) (F : Finset ℤ) :=
    (frame n D W G t).filter fun z => signedDet z∉F

theorem frame_delete (hs : shallow n D) (ht : TauCap n D u) (hw : 0<W)
    (t : ℝ) (F : Finset ℤ) (G : ℕ) :
    smallCorr n D W G t ≤ F.card * (2*singleFee n D W u) +
      ∑ z∈surviving n D W G t F,crossTerm n D z := by
  rw [frame_eq,← sum_filter_add_sum_filter_not _ (fun z => signedDet z∈F)]
  refine add_le_add ?_ le_rfl
  have h : (frame n D W G t).filter (fun z => signedDet z∈F) ⊆
    (frontPairs D W t).filter (fun z => detAt z.1 z.2∈F) :=
      filter_subset_filter (fun z => signedDet z∈F) (filter_subset ..)
  exact (sum_le_sum (fun z _ => (le_abs_self _).trans (cross_price n D z))).trans
    ((sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => gram_nn ..)).trans (chosen_price hs ht hw t F))

def detCap (b w : ℕ) := 2^(b/4-128*w-7*capExp b w)

theorem exp_room (g : LargeAt n w) (hw : 512≤w) :
    128*w+15*capExp (bits n) w+3 ≤ bits n/4-4*w := by
  have h := g.linear
  have hs : capExp (bits n) w ≤ 4*bits n/256+1 := by
    unfold capExp
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by decide)) _
  omega

theorem LargeAt.fourG (g : LargeAt n w) (hw : 512≤w) :
    4*smallG (bits n) w ≤ windowAt n w := by
  apply le_trans _ g.width_min
  rw [smallG,mul_comm,show (4:ℕ)=2^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := exp_room g hw;omega)

theorem LargeAt.det_factor (g : LargeAt n w) (hd : D≤2*spanT n) :
    8*logPrice n D^2*har D^2 ≤ 2^(64*w) := by
  have h := g.fee_scale hd 0
  rw [commonFee,pow_zero,one_pow,mul_one,mul_zero,add_zero] at h
  have hh : 0≤logPrice n D*har D := mul_nonneg (logPrice_nn ..) (har_nn ..)
  have ha : 4*logPrice n D*har D ≤ 2^(32*w) := by
    apply le_trans _ h
    have ht : (1:ℝ) ≤ (↑(bits n+2:ℕ):ℝ)+3 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (bits n)]
    apply le_trans _ (le_mul_of_one_le_right (by nlinarith : 0 ≤ 16*logPrice n D*har D) ht)
    nlinarith
  have ht := pow_le_pow_left₀ (by nlinarith) ha 2
  rw [← pow_mul,show 32*w*2=64*w by omega] at ht
  nlinarith [sq_nonneg (logPrice n D * har D)]

end
end A262954.Window

