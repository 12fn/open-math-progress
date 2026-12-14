import R6bn
open OMA.S_oeis_a262954
namespace A262954
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

theorem qgap (g : works n H p r) (hi : i ∈ line H (p^2) r) (hn : (4*(Z*H))^4 ≤ n)
    (ha : A ≤ Z) : 2*A*(top n p-quotient n p i) ≤ top n p := by
  have hp : 0 < p^2 := Nat.zero_lt_of_lt g.1
  have hu := RedLog.residual_le n i
  have hv := Bands.gap_size hn ha (mem_range.mp (mem_filter.mp hi).1)
  have ht : p^2*top n p ≤ 8*n+1 := Nat.mul_div_le ..
  have hb := g.eq hi
  apply (Nat.le_div_iff_mul_le hp).mpr
  rw [mul_comm _ (p^2),mul_left_comm,Nat.mul_sub,hb]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ht _)) hv

theorem q_le (n p i : ℕ) : quotient n p i ≤ top n p :=
  Nat.div_le_div_right (RedLog.residual_le n i)

theorem qdiv (hn : (2*H)^4 ≤ n) (g : works n H p r) (hi : i ∈ survivorsP n H Z p r) :
    rdiv Z (quotient n p i) = (quotient n p i).divisors := by
  have hv := rough_of_dvd (pool_rough hn (member hi).1)
    (Nat.div_dvd_of_dvd (g.2 i (member hi).2))
  exact filter_true_of_mem fun _ hm => rough_of_dvd hv (Nat.mem_divisors.mp hm).1

def measured (c n Z H p r X : ℕ) := ∑ i ∈ survivorsP n H Z p r, Joint.near c X (quotient n p i)

end
end Divide
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open DivSum (sigma)

theorem upper (hc : c=1 ∨ c=2) (hn : (4*(Z*H))^4 ≤ n)
    (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z) (hr : 0 < R) (ha : 0 < A) (ha' : A ≤ Z)
    (f : branch c n Z p) (g : works n H p r) (hf : ¬ GoalAt n) :
    ∑ k ∈ range A, (measured c n Z H p r (leftEnd R A k) +
      measured c n Z H p r (rightEnd (top n p) R A k)) ≤
      (survivorsP n H Z p r).card*(2:ℝ)^K + A*8 := by
  have h₁ := MainWeight.size_of_gap hz hn
  let P := survivorsP n H Z p r
  have h₂ (i) (hi : i ∈ P) :
      ∑ k ∈ range A, (near c (leftEnd R A k) (quotient n p i) +
        near c (rightEnd (top n p) R A k) (quotient n p i)) ≤
        (2:ℝ)^K + A*(sigma c (quotient n p i):ℝ) := by
    have h₆ := (member hi).2
    have h₇ := out_odd f g h₆
    have h₃ : 0 < quotient n p i := by omega
    have h₄ := q_le n p i
    have hh := paired_sum c hr ha h₃ h₄ (qgap g h₆ hn ha') h₇
    have hv := rdiv_card hz h₃ (h₄.trans ((Nat.div_le_self ..).trans hu))
    rw [qdiv h₁ g hi] at hv
    have h₅ := (sum_le_sum (fun k _ => le_abs_self _)).trans hh
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at h₅
    exact sub_le_iff_le_add.mp (h₅.trans (by exact_mod_cast hv))
  have hv := sum_le_sum h₂
  rw [sum_comm,sum_add_distrib (s:=P),sum_const,nsmul_eq_mul,← mul_sum] at hv
  simp only [measured,← sum_add_distrib]
  apply hv.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (small_score hc h₁ f g hf) (by positivity))

end
end Divide

end A262954
