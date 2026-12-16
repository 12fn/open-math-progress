import TransCharacter6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

theorem Model.gain (hm : Model (L^144) f h r) (hp : 0<L) (hl : 10^24≤log L)
    (hr : log L≤H r (L^140)-H r (L^136)) :
    1/1000≤H f (L^144)-H f (L^136) := by
  have hl' : 0<log L := by linarith
  have ha : L^136≤L^140 := Nat.pow_le_pow_right hp (by decide)
  have hb : L^140≤L^144 := Nat.pow_le_pow_right hp (by decide)
  have hh : 1≤H h (L^4) := hm.one (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    (Nat.pow_le_pow_right hp (by decide))
  have ht := hm.band ha hb (N:=L^4) (by rw [← pow_add])
  rw [Nat.cast_pow,log_pow] at ht
  norm_num at ht
  have hu : H h (L^4)≤144*(H h (L^144)-H h (L^136)) := by
    apply le_of_mul_le_mul_left _ hl'
    linarith only [ht,mul_le_mul_of_nonneg_right hr (show 0≤H h (L^4) by linarith)]
  have hc := hm.compare hp (by linarith) (ha.trans hb)
  have he := hm.early (ha.trans hb)
  rw [Nat.cast_pow,log_pow] at he
  norm_num at he
  have hw : total h (L^136)/(L^136:ℕ)≤H h (L^4)/1000 := by
    rw [Nat.cast_pow,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hl'
    have hs := mul_le_mul_of_nonneg_left hc (show 0≤(L:ℝ)^136 by positivity)
    have hf := mul_le_mul_of_nonneg_right hl
      (show 0≤H h (L^4)*(L:ℝ)^136 by exact mul_nonneg (by linarith) (by positivity))
    linarith only [he,hs,hf,show 0≤H h (L^4)*(L:ℝ)^136 by exact mul_nonneg (by linarith) (by positivity)]
  linarith only [hm.harmonic (ha.trans hb),hu,hw,hh]

end FourSquareRefinement.Transfer
