import Swift
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem root_thirty (hc : ¬(X n).Prime) : 2^30 * B b ≤ X b := by
  have hb := h.root112 hc
  have h1 := h.next_square hc
  nlinarith only [h1, Nat.mul_le_mul_right (B b) hb, Nat.zero_le (B b)]

theorem eight_mass (hc : ¬(X n).Prime) {E : Finset ℕ} (he : E.card ≤ 8) :
    X b < 2^20 * kept E b n := by
  have hs := Nat.sqrt_le_sqrt he
  rw [show Nat.sqrt 8=2 by decide +kernel] at hs
  have hu := h.precise_drop E
  rw [max_eq_right hs] at hu
  have ht := h.drop_time hc E
  unfold T at ht
  have hv := Nat.mul_le_mul_right (B b) (Nat.add_le_add_right he 1)
  have hb := h.root_thirty hc
  have hh := h.root112 hc
  unfold expense at hu
  norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at hu
  linarith only [hh,hb,ht,hv,hu]

end Cycle

def trimProd (b n w : ℕ) (E : Finset ℕ) := ∏ i ∈ events b n \ E, (w+g i)

theorem trim_mass {E : Finset ℕ} {A : ℕ} (hw : 0 < w)
    (he : ∀ i ∈ events b n \ E, g i ≤ w)
    (hp : trimProd b n w E ≤ 2^A * w^(events b n \ E).card) :
    kept E b n ≤ 2*(A*w) := by
  have hh := prod_le_prod' (s:=events b n \ E) (fun i hi => by
    simpa only [min_eq_left (he i hi)] using soft_min hw (g i))
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,prod_pow] at hh
  have ht := hh.trans (Nat.pow_le_pow_left hp (2*w))
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm (2*w),mul_left_comm A 2 w] at ht
  rw [kept_complement]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right ht (by positivity))

end ZeroSpacing



