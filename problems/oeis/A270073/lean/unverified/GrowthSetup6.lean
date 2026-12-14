import GrowthAbs6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}


structure Band (X A B Y : ℕ) (t : ℝ) : Prop where
  ht : 10^6≤t
  hy : 0<Y
  hx : Y≤X
  ha : X≤A
  hb : A≤B
  div : B≤X*Y
  big : 10^6*t≤log X
  width : log B-log A=2*t
  high : log B-log X=8*t

variable {t : ℝ}
lemma Band.xpos (b : Band X A B Y t) : 0<X := b.hy.trans_le b.hx

lemma Band.pos (b : Band X A B Y t) : 0<t := by linarith [b.ht]

lemma Data.close (z : Data X f h r) (b : Band X A B Y t) :
    H (norm h) B-H h X ≤ H h X/10000 := by
  have hh := z.abs_tail b.xpos (b.ha.trans b.hb)
  rw [b.high,z.norm_eq le_rfl] at hh
  have ht := z.toModel.one b.xpos le_rfl
  have he := norm_mono h (b.ha.trans b.hb)
  rw [z.norm_eq le_rfl] at he
  have hu := mul_le_mul_of_nonneg_right b.big (sub_nonneg.mpr he)
  have hv := mul_le_mul_of_nonneg_right b.ht (show 0≤H (norm h) B by linarith)
  apply le_of_mul_le_mul_left _ b.pos
  linarith only [hh,hu,hv,mul_le_mul_of_nonneg_left he b.pos.le,
    mul_nonneg b.pos.le (show 0≤H h X by linarith),show 0≤H (norm h) B by linarith]

noncomputable def term (h r : ArithmeticFunction ℝ) (A B i : ℕ) :=
  h i/i*(H r (B/i)-H r (A/i))

lemma Data.term_abs (z : Data X f h r) (ha : 0<A) (hb : A≤B) (hi : i∈Icc 1 B) :
    |term h r A B i| ≤ 2*(log B-log A+8)*(norm h i/i) := by
  rw [term,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i),mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((delta r (Nat.div_le_div_right hb)).trans (z.absolute ha hb hi)) (norm_nonneg h i)

end FourSquareRefinement.Growth
