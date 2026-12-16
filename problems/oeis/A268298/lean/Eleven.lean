import Special
open Finset OMA.S_oeis_a268298
namespace A268298

lemma scale_opposition {k p q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq5 : 5 ≤ q) (hqp : q < p) (hl : 3*p ≤ 2*(3^(k+1)*q))
    (hs : 9*3^(k+1) ≤ q*p)
    (hc : 2*(q*p*p^s).choose (3^(k+1)*p^s-1) <
      (3^(k+1)*q*p^s).choose (p*p^s-1)) :
    a (3^k*(q*p^(2*s+1))) ≠ 1 := by
  let t : ℕ := 3^(k+1)
  let X := p^s
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hX : 0 < X := by unfold X;positivity
  have ht : 0 < t := by unfold t;positivity
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  obtain ⟨ho,h3⟩ := odd_two_prime hp hq hq5 hqp (2*s+1)
  have hh : p^(s+1)*(q*X)=q*p^(2*s+1) := by
    rw [mul_left_comm,← pow_add,show s+1+s=2*s+1 by omega]
  have hd : 3 ≤ p^(s+1) := le_trans (by omega : 3 ≤ p)
    (Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega)))
  have hbig : 3*p^(s+1) ≤ 2*(t*(q*X)) := by
    change 3*p ≤ 2*(t*q) at hl
    rw [pow_succ',← mul_assoc t q X,← mul_assoc,← mul_assoc 2]
    exact Nat.mul_le_mul_right _ hl
  let P := p^(s+1)*(t*(q*X))
  have heP : P=t*X*(q*p*X) := by unfold P X;rw [pow_succ];ring
  have hS : 9*(t*X)^2 ≤ P := by
    rw [heP,sq]
    change 9*t ≤ q*p at hs
    nlinarith only [Nat.mul_le_mul_right (t*X*X) hs]
  have hC : 2*mag P (t*X) < mag P (p^(s+1)) := by
    rw [mag_prod (by positivity : 0 < t*X) heP,mag_prod (by positivity : 0 < p^(s+1)) rfl,
      pow_succ' p s,← mul_assoc t q X]
    exact hc
  have hsum : ∑ i ∈ Ico 1 (t*X+1),mag P i < mag P (p^(s+1)) := by
    rw [sum_Ico_succ_top (show 1 ≤ t*X from Nat.mul_pos ht hX)]
    have := mag_total (by positivity) hS
    exact lt_trans (Nat.add_lt_add_right this _ ) (by rw [← two_mul];exact hC)
  intro he
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposing_exists h3 he (by omega : 1 < p^(s+1))
    (by positivity) hh (min_eq_right (by change p^(s+1) ≤ t*(q*X);omega))
    (by change t*(q*p^(2*s+1))=P;unfold P;rw [← hh];ring) hd hbig hS hsum
  have hsg := cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx
    (by omega : 1 < p^(s+1)) hxy hh hn
  have hx' : t*y < x := (hsg.resolve_left (fun h => by have hlt : t*(q*X) < p^(s+1) := h.2;omega)).2
  have hy' : X < y := (Nat.mul_lt_mul_left ht).mp (hb.trans_le (min_le_left _ _))
  have hp' : p^(s+1)<x := by
    by_contra! h
    have hQ := (Nat.mul_le_mul_left_iff (by positivity : 0 < p^(s+1))).mp
      (show p^(s+1)*(q*X) ≤ p^(s+1)*y by rw [hh,← hxy];exact Nat.mul_le_mul_right _ h)
    have := Nat.mul_le_mul_left t hQ
    omega
  have hyq : y < q*p^s := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_lt_of_le hp' h hy).ne (hh.trans hxy.symm)
  exact hy'.not_ge (before_qpow hp hq hqp ((mul_comm y x).trans hxy) hyq)

lemma thirteen_eleven {s : ℕ} (hs : 0 < s) :
    a (3^1*(11*13^(2*s+1))) ≠ 1 :=
  scale_opposition (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (thirteen_weight (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hs.ne')))
#print axioms thirteen_eleven
