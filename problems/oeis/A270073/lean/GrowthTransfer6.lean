import GrowthEndpoint6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}


lemma replace (z : Data X f h r) (hn : 0<N) (hb : N≤B) :
    |H f N-H h N*partialChi B|≤ total (norm h) N/N := by
  rw [z.eqn,H_conv]
  conv_lhs => arg 1; rhs; lhs;rw [H,total]
  rw [total,sum_mul,← sum_sub_distrib,Finset.sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hp := (mem_Icc.mp hi).1
  have hp' : 0<(i:ℝ) := by positivity
  have hn' : 0<(N:ℝ) := by positivity
  have ht : |H base (N/i)-partialChi B|≤(i:ℝ)/N := by
    rw [abs_sub_comm]
    apply le_trans (Weight.tail ((Nat.div_le_self N i).trans hb))
    rw [div_le_div_iff₀ (by positivity) hn']
    linarith only [fl_lt N hp]
  rw [← mul_sub,abs_mul,abs_div,abs_of_nonneg hp'.le]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0≤|h i|/i)).trans
  change _≤|h i|/N
  exact le_of_eq (by field_simp)

variable {t : ℝ} (z : Data X f h r) (b : Band X A B Y t)
include z b

lemma Data.endpoint (ha : A≤N) (hb : N≤B) :
    |log B*(H f N-H h N*partialChi B)|≤52*H h X := by
  have ht := z.toModel.one b.xpos le_rfl
  have hn := (b.xpos.trans_le b.ha).trans_le ha
  have hp := hn.trans_le hb
  have hu := log_le_log (show 0<(X:ℝ) by exact_mod_cast b.xpos)
    (show (X:ℝ)≤N by exact_mod_cast b.ha.trans ha)
  have hv := log_nonneg (show 1≤(B:ℝ) by exact_mod_cast hp)
  rw [abs_mul,abs_of_nonneg hv]
  apply le_trans (mul_le_mul_of_nonneg_left (replace z hn hb) hv)
  have hs : 0≤total (norm h) N := sum_nonneg fun _ _ => abs_nonneg _
  have hh := mul_le_mul_of_nonneg_right (show log B≤2*log N by linarith [b.high,b.big,b.ht]) hs
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<(N:ℝ))]
  have he : H (norm h) N≤2*H h X := by linarith only [norm_mono h hb,z.close b,ht]
  linarith only [hh,z.early N,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) N)]

end FourSquareRefinement.Growth
