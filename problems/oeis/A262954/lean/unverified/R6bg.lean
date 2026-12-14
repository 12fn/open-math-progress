import R6bf
open OMA.S_oeis_a262954
namespace A262954
namespace Flex
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

set_option exponentiation.threshold 1024

structure Params (q u w K s : ℕ) : Prop extends Enough u w K s where
  many : 100*(q+1)*w ≤ s

theorem Params.large (e : Params q u w K s) : 1000 ≤ w := by
  have ht : 2^257 ≤ (2:ℕ)^(256+u+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact le_trans (show 1000 ≤ 120*2^257+124 by decide)
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 120 ht) 124).trans e.size)

theorem Params.high' (e : Params q u w K s) : high s := by
  have ht : 2^257 ≤ (2:ℕ)^(256+u+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ((Nat.add_le_add_right (Nat.mul_le_mul_left 120 ht) 124).trans e.size).trans e.le

theorem Params.grow (e : Params q u w K s) (d : ℕ) :
    Params q u (2^d*w) (2^d*K) (2^d*s) := by
  have h₁ := Nat.one_le_pow d 2 (by decide)
  refine ⟨⟨Nat.mul_le_mul_left _ e.le,e.size.trans (Nat.le_mul_of_pos_left _ h₁),?_⟩,?_⟩
  · have ht := Nat.mul_le_mul_left (2^d) e.rich
    linarith only [ht,h₁]
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ e.many

theorem choices (q : ℕ) : ∃ u w s, Params q u w (241*s) s := by
  let Q := 100*(q+1)
  let u := 256*Q
  let w := 120*2^(256+u+1)+124
  have h : 1 ≤ w := by unfold w;omega
  have hQ : 1 ≤ Q := by unfold Q;omega
  exact ⟨u,w,Q*w,⟨⟨Nat.le_mul_of_pos_left _ hQ,le_rfl,by
    change Q*w+(241*(Q*w)+2)+124 ≤ (256+256*Q)*w
    linarith only [h,Nat.zero_le (Q*w)]⟩,le_rfl⟩⟩

theorem enlarge (g : Base n D j K s) (hy : cutoff j ≤ Y) (hd : D ≤ H)
    (hn : (4*(Y*H))^4 ≤ n) : Base n H j K s :=
  ⟨le_trans (by gcongr) hn,g.roof,g.room.trans hd,g.high,g.limit,g.wide⟩

end
end Flex
namespace Flex
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

def atLeast (K s : ℕ) := 500+s+8*(K+7)

theorem budget_le (hj : atLeast K s ≤ j) : Joint.budget K s j ≤ cutoff j := by
  unfold Joint.budget MainWeight.cap cutoff
  rw [← pow_add]
  unfold atLeast at hj
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (Loss.square_le_pow (by omega : 10 ≤ j))
  nlinarith [show 500 ≤ j by omega]

theorem log_le (hj : atLeast K s ≤ j) (hm : cutoff j ≤ M) :
    2^(240*j+124+s+1) ≤ (Nat.log 2 M+1)^241 := by
  have h : 2^j ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by decide) hm
  apply le_trans _ (Nat.pow_le_pow_left (h.trans (Nat.le_succ _)) 241)
  rw [← pow_mul]
  unfold atLeast at hj
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem floor_large (e : Params q u w K s) (hj : atLeast K s ≤ j)
    (hh : cutoff j^(29*s) ≤ H) (hp : 0 < m) (hm : m ≤ cutoff j^(4*w)) :
    cutoff j^(20*s) ≤ start H m K s j := by
  have hb : 0 < Joint.budget K s j := by unfold Joint.budget MainWeight.cap; positivity
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp hb)).mpr
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm (budget_le hj)))
  rw [← pow_succ,← pow_add]
  exact le_trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (cutoff_le _))
    (by have := e.large; have := e.le; omega)) hh

theorem span_bound (e : Params q u w K s) (hj : atLeast K s ≤ j)
    (hh : cutoff j^(29*s) ≤ H) (hp : 0 < m) (hm : m ≤ cutoff j^(4*w)) :
    H ≤ cutoff j^(4*w+2)*start H m K s j := by
  have hz := cutoff_le j
  have hv := floor_large e hj hh hp hm
  have ht : 1 ≤ start H m K s j := (Nat.one_le_pow _ _ (by omega)).trans hv
  have hb : 0 < Joint.budget K s j := by unfold Joint.budget MainWeight.cap; positivity
  apply le_trans (Nat.lt_mul_div_succ H (Nat.mul_pos hp hb)).le
  rw [pow_succ,pow_succ, mul_assoc (_^_ * _)]
  apply Nat.mul_le_mul (Nat.mul_le_mul hm (budget_le hj))
  change start H m K s j + 1 ≤ _
  exact le_trans (by omega : start H m K s j+1 ≤ 2*start H m K s j)
    (Nat.mul_le_mul_right _ hz)

end
end Flex

end A262954
