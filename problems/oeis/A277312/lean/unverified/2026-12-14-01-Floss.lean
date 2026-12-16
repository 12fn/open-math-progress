import Ffreq
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma loss_at_prime {R k l : ℕ} {t L : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hr : 1 ≤ Real.log R) (hl : l ≤ R) (hp : l.Prime)
    (hc : (t-t^2) * (L / ((l-1:ℕ):ℝ)) - 40 * Real.log R ≤ t * cnt l k) :
    (t-t^2)*L*logShare l - 41*(Real.log R)^2 ≤
      t * Real.log ((l^(cnt l k-1):ℕ):ℝ) := by
  have hh : (cnt l k:ℝ) ≤ ((cnt l k-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show cnt l k ≤ cnt l k - 1 + 1 by omega)
  have hs : (t-t^2) * (L / ((l-1:ℕ):ℝ)) - 41 * Real.log R ≤ t * ((cnt l k-1:ℕ):ℝ) := by
    linarith only [hc,mul_le_mul_of_nonneg_left hh ht.le,ht1,hr]
  have hlog := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < l) (Nat.cast_le.mpr hl)
  rw [Nat.cast_pow,Real.log_pow,logShare]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [mul_le_mul_of_nonneg_right hs (log_nat_nonneg l),
    mul_le_mul_of_nonneg_left hlog (log_nat_nonneg R)]

lemma loss_sum {R k Q e : ℕ} {t L : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hL : 0 ≤ L) (hr : 1 ≤ Real.log R) (hq : Q ≤ R) (hQ : 0 < Q)
    (hsmall : (Q:ℝ)*(Real.log R)^2 ≤ R)
    (hc : ∀ l ∈ (Nat.primesLE Q).erase e,
      (t-t^2) * (L / ((l-1:ℕ):ℝ)) - 40 * Real.log R ≤ t * cnt l k) :
    (t-t^2)*L*(Real.log Q - 2) - 41*(R:ℝ) ≤ t * Real.log (loss ((Nat.primesLE Q).erase e) k) := by
  let S := (Nat.primesLE Q).erase e
  have hp (l : ℕ) (hl : l ∈ S) := Nat.mem_primesLE.mp (mem_of_mem_erase hl)
  have hs := sum_le_sum (s:=S) (fun l hl => loss_at_prime ht ht1 hr
    ((hp l hl).1.trans hq) (hp l hl).2 (hc l hl))
  have hn (l : ℕ) (hl : l ∈ S) : ((l^(cnt l k-1):ℕ):ℝ) ≠ 0 := by
    have := (hp l hl).2.pos
    positivity
  rw [loss,Nat.cast_prod,Real.log_prod hn]
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,← mul_sum] at hs
  have hcard : S.card ≤ Q := by
    have hsub : S ⊆ Icc 1 Q := fun l hl => mem_Icc.mpr ⟨(hp l hl).2.pos,(hp l hl).1⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  refine le_trans ?_ hs
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left (logShare_small hQ e)
      (mul_nonneg (by nlinarith : 0 ≤ t-t^2) hL)
  · have h := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg (Real.log R))).trans hsmall
    linarith only [h]
#print axioms loss_sum
end OMA.A277312
