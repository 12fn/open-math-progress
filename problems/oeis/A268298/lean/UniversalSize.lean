import LargeOdd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma poly_ratio {x : ℕ} (hx : 256 ≤ x) :
    8*(x+1)^2*18496^x < 19500^x := by
  have h1 := exp_poly (a:=18496) (b:=19010) (c:=4) (k:=1) (by decide : 0 < 256)
    (by decide) hx (by decide +kernel) (by decide)
  have h2 := exp_poly (a:=19010) (b:=19500) (c:=2) (k:=1) (by decide : 0 < 256)
    (by decide) hx (by decide +kernel) (by decide)
  simp only [one_mul] at h1 h2
  convert! lt_trans (Nat.mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2*(x+1))) h2 using 1
  ring

lemma rational_lower {D T Q l : ℕ} (hq : 256 ≤ Q) (hd : 256*Q ≤ D)
    (ht : D ≤ T+2*Q) (hl : D*T=Q*l) :
    (Q+1)*(195*D^2) ≤ 2*(100*Q^2)*(l+1-Q) := by
  have hh := Nat.mul_le_mul_left D ht
  have hn := Nat.mul_le_mul_left D hd
  have h1 : 256*Q^2 ≤ Q*D := by nlinarith
  have h2 : Q ≤ l+1 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left Q h]
  have h3 := congrArg (Q * ·) hl
  have h4 := congrArg (Q^2 * ·) (Nat.sub_add_cancel h2)
  nlinarith only [h3,h4,Nat.mul_le_mul_left Q hh,Nat.mul_le_mul_left Q hn,
    Nat.mul_le_mul_left Q h1,Nat.mul_le_mul_left (D^2) hq,
    Nat.zero_le (Q^2),Nat.zero_le (Q^3)]
#print axioms rational_lower

lemma universal_lower {D T Q l h : ℕ} (hq : 256 ≤ Q) (hd : 256*Q ≤ D)
    (hd' : D ≤ 2*Q^2) (ht : T < D) (hl : D*T=Q*l)
    (hh : h+T=D+1) (he : l.choose (Q-1) ≤ 2*D.choose h) : 2*Q < h := by
  by_contra! hn
  have hd0 : 0 < D := by omega
  have hqt : Q ≤ T := by omega
  have hql : Q ≤ l := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < Q)).mp
    rw [← hl]
    exact Nat.mul_le_mul (by omega) hqt
  have hlu : l ≤ 4*Q^2*Q := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < Q)).mp
    rw [← hl]
    exact (Nat.mul_le_mul hd' (ht.le.trans hd')).trans_eq (by ring)
  have hu := bin_upper_nat (n:=D) (a:=136*D) (b:=100*Q) (by omega : 0 < 2*Q)
    (by exact le_of_eq (by ring))
  have hb := bin_lower_nat (rational_lower hq hd (by omega : D ≤ T+2*Q) hl)
  have hs := choose_prev_lower (by omega : 0 < Q) hql (by omega : l-Q+1 ≤ 4*Q^2*Q)
  have hm := he.trans (Nat.mul_le_mul_left 2 (bin_monotone_half hn (by omega)))
  have hu' := Nat.mul_le_mul_left ((100*Q)^(2*Q)) hm
  rw [mul_left_comm] at hu'
  replace hu' := hu'.trans (Nat.mul_le_mul_left _ hu)
  have hx := Nat.mul_lt_mul_of_pos_right (poly_ratio hq) (by positivity : 0 < (D^2)^Q)
  rw [mul_assoc,← mul_pow,← mul_pow,show 18496*D^2=(136*D)^2 by ring,
    ← pow_mul,show 19500*D^2=100*(195*D^2) by ring,mul_pow 100] at hx
  apply hx.not_ge
  apply (Nat.mul_le_mul_left _ hb).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)).trans
  rw [show ∀ a b c d : ℕ, a*(b*(c*d))=c*(a*b*d) by intros;ring,← mul_pow,
    show 100*(100*Q^2)=(100*Q)^2 by ring,← pow_mul]
  apply (Nat.mul_le_mul_left _ hu').trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)
#print axioms universal_lower

lemma universal_upper {D T Q l h : ℕ} (hq : 256 ≤ Q) (ho : Odd Q) (hd : 256*Q ≤ D)
    (ht : T < D) (ht' : 2*D < 3*T) (hl : D*T=Q*l)
    (hh : h+T=D+1) (he : D.choose h ≤ 2*l.choose (Q-1)) : 2*h < 5*Q := by
  by_contra! hn
  have hd0 : 0 < D := by omega
  obtain ⟨m,hm⟩ := ho
  have hm0 : 0 < m := by omega
  have h5 : 5*m ≤ h := by omega
  have hu := bin_upper_nat (n:=l) (a:=4*D^2) (b:=Q^2) (by omega : 0 < 2*m)
    (by
      have h1 : Q*l ≤ D^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left Q h1,Nat.mul_le_mul_left (D^2) (by omega : 68*Q ≤ 100*(2*m))])
  have hb := bin_lower_nat (n:=D) (a:=3*D) (b:=4*Q) (k:=5*m) (by
    have hv : 2*m*D+D=Q*D := by nlinarith
    nlinarith [congrArg (Q * ·) (Nat.sub_add_cancel (show 5*m ≤ D+1 by omega))])
  rw [show Q-1=2*m by omega] at he
  have hc := (bin_monotone_half h5 (by omega : 2*h ≤ D)).trans he
  have hh' := Nat.mul_le_mul_left ((Q^2)^(2*m)) (hb.trans (Nat.mul_le_mul_left _ hc))
  rw [mul_left_comm _ ((4*Q)^(5*m)),mul_left_comm _ 2] at hh'
  have hv : (4*Q)^5*(2*(4*D^2)^2) < (Q^2)^2*(3*D)^5 := by
    have hq0 : 0 < Q := by omega
    have h0 : 0 < Q^4*D^4*D := by positivity
    nlinarith only [Nat.mul_le_mul_left (Q^4*D^4) hd, h0]
  have hw := (Nat.pow_lt_pow_iff_left hm0.ne').mpr hv
  rw [mul_pow,mul_pow 2,mul_pow _ ((3*D)^5),← pow_mul (4*Q),← pow_mul (4*D^2),← pow_mul (Q^2),← pow_mul (3*D)] at hw
  exact hw.not_ge (hh'.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hm0.ne')) hu)))
#print axioms universal_upper
