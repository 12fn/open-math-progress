import EntSpan
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_rate_log {a b : ℕ} (ha : 0 < a) (hb : a < b) :
    Real.log ↑(rateNum b) - Real.log ↑(rateDen a b) = binEntropy a b := by
  have h : 0 < b-a := by omega
  unfold rateNum rateDen binEntropy
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_sub hb.le]
  ring

lemma ent_rate_cmp {P a b c d : ℕ} (ha : 0 < a) (hb : a < b) (hc : 0 < c) (hd : c < d)
    (hab : P=a*b) (hcd : P=c*d) (hm : mag P a ≤ 4*P*mag P c) :
    binEntropy a b - binEntropy c d ≤ 4*Real.log (2*P:ℝ) := by
  have hp : 0 < P := by rw [hab];exact Nat.mul_pos ha (by omega)
  have h1 := (rate_prev (D:=1) ha hb (by decide) (show b ≤ P from hab.symm ▸ Nat.le_mul_of_pos_left b ha)).2
  have h2 := (rate_prev (D:=1) hc hd (by decide) (show d ≤ P from hcd.symm ▸ Nat.le_mul_of_pos_left d hc)).1
  simp only [scaledC,mul_one,pow_one] at h1 h2
  rw [mag_prod ha hab,mag_prod hc hcd] at hm
  have h3 : rateNum b*rateDen c d ≤ (2*P)^4*rateNum d*rateDen a b := by
    calc
      _ ≤ (P+1)*P*((4*P*d.choose (c-1))*rateDen a b)*rateDen c d :=
        (Nat.mul_le_mul_right _ h1).trans (by gcongr)
      _ = (P+1)*P*(4*P)*(d.choose (c-1)*rateDen c d)*rateDen a b := by ring
      _ ≤ (2*P)*P*(4*P)*(P*rateNum d)*rateDen a b := by gcongr;omega
      _ = 8*P^4*rateNum d*rateDen a b := by ring
      _ ≤ _ := by rw [mul_pow];gcongr;decide
  have h4 := rate_num_pos (by omega : 0 < b)
  have h5 := rate_den_pos ha hb
  have h6 := rate_num_pos (by omega : 0 < d)
  have h7 := rate_den_pos hc hd
  have h := Real.log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr h3)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
  rw [← ent_rate_log ha hb,← ent_rate_log hc hd]
  norm_num at h
  linarith

