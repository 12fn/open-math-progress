import TransFirst6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}
variable (hm : Model X f h r)
include hm

lemma Model.scale (hp : 0<M) (hmn : M≤N) (hN : N≤X)
    (hl : 96≤log N) (he : 3*log N≤4*log M) :
    H h N≤24*H h M := by
  have hh := hm.lower hp hmn hN
  have hu := hm.upper hN
  have ha := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (hm.mono hmn hN))
  have hb := mul_le_mul_of_nonneg_right hl (show 0≤H h N by linarith [hm.one (by omega) hN])
  apply le_of_mul_le_mul_left _ (show 0<log N by linarith)
  have hc := mul_nonneg (show 0≤log N by linarith) (show 0≤H h M by linarith [hm.one hp (hmn.trans hN)])
  linarith only [hh,hu,ha,hb,hc]

lemma Model.grow (hp : 0<L) (hl : 30≤log L)
    (hi : 4≤ i) (hij : i≤j) (hj : 3*j≤4*i) (hX : L^j≤X) :
    H h (L^j)≤24*H h (L^i) := by
  apply hm.scale (by positivity) (Nat.pow_le_pow_right hp hij) hX
  · rw [Nat.cast_pow,log_pow]
    have h : (4:ℝ)≤j := by exact_mod_cast hi.trans hij
    nlinarith
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]
  have h : 3*(j:ℝ)≤4*i := by exact_mod_cast hj
  nlinarith

lemma Model.compare (hp : 0<L) (hl : 30≤log L) (hX : L^136≤X) :
    H h (L^136)≤10^20*H h (L^4) := by
  have h (i j : ℕ) (ha : 4≤ i) (hb : i≤j) (hc : 3*j≤4*i) (hd : j≤136) :=
    hm.grow hp hl ha hb hc ((Nat.pow_le_pow_right hp hd).trans hX)
  have ho := hm.one (show 1≤L^4 by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) ((Nat.pow_le_pow_right hp (show 4≤136 by decide)).trans hX)
  linarith only [ho,h 4 5 (by decide) (by decide) (by decide) (by decide),
    h 5 6 (by decide) (by decide) (by decide) (by decide),
    h 6 8 (by decide) (by decide) (by decide) (by decide),
    h 8 10 (by decide) (by decide) (by decide) (by decide),
    h 10 13 (by decide) (by decide) (by decide) (by decide),
    h 13 17 (by decide) (by decide) (by decide) (by decide),
    h 17 22 (by decide) (by decide) (by decide) (by decide),
    h 22 29 (by decide) (by decide) (by decide) (by decide),
    h 29 38 (by decide) (by decide) (by decide) (by decide),
    h 38 50 (by decide) (by decide) (by decide) (by decide),
    h 50 66 (by decide) (by decide) (by decide) (by decide),
    h 66 88 (by decide) (by decide) (by decide) (by decide),
    h 88 117 (by decide) (by decide) (by decide) (by decide),
    h 117 136 (by decide) (by decide) (by decide) (by decide)]

end FourSquareRefinement.Transfer
