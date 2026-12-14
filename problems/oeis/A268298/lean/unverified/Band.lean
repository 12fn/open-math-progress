import Tenth
open Finset OMA.S_oeis_a268298
namespace A268298

lemma band_cancel {x y z a : ℕ} (ha : 0 < a)
    (hl : 2*(z*a)<x*a+1-y*a) (hu : 2*(x*a+1-y*a)<5*(z*a)) :
    y+2*z ≤ x ∧ 2*x < 2*y+5*z := by
  constructor
  · apply (Nat.mul_le_mul_right_iff ha).mp
    rw [add_mul,mul_assoc];omega
  apply (Nat.mul_lt_mul_right ha).mp
  rw [add_mul,mul_assoc,mul_assoc 2 y,mul_assoc 5 z];omega

lemma band_above {p t b : ℕ} (hp : 256 ≤ p) (hb : 3 ≤ b)
    (hl : p^b*p+2*t ≤ t*p) (hu : 2*(t*p) < 2*(p^b*p)+5*t) :
    p^b+2*p^(b-1)+3*p^(b-2) < t ∧ t < p^b+3*p^(b-1) := by
  have hp0 : 0 < p := by omega
  have hp1 : p^(b-1)*p=p^b := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hp2 : p^(b-2)*p=p^(b-1) := by rw [← pow_succ,show b-2+1=b-1 by omega]
  have ht : p^b < t := by
    apply (Nat.mul_lt_mul_right hp0).mp
    have : 0 < t := by by_contra! h;rw [show t=0 by omega,zero_mul] at hu hl;omega
    omega
  have ht' : p^b+2*p^(b-1)<t := by
    apply (Nat.mul_lt_mul_right hp0).mp
    rw [add_mul,mul_assoc 2 _ p,hp1];omega
  constructor
  · apply (Nat.mul_lt_mul_right hp0).mp
    rw [add_mul,add_mul,mul_assoc 2 _ p,mul_assoc 3 _ p,hp1,hp2]
    omega
  by_contra! hn
  have h := Nat.mul_le_mul_right (p-3) hn
  rw [Nat.mul_sub,Nat.mul_sub,add_mul _ _ p,add_mul _ _ 3,mul_assoc 3 _ p,hp1] at h
  have h' := Nat.mul_le_mul_left (p^(b-1)) hp
  have := Nat.mul_le_mul_left t hp
  omega

theorem pure_band {p b m k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hb : 3 ≤ b)
    (hm : 0 < m) (hl : 2*p^b < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^b)
    (he : a (3^k*p^(b+2*m))=1) :
    let t := 3^(k+1)
    (t+2*p^(b-1)<p^b ∧ 2*p^b<2*t+5*p^(b-1)) ∨
    (p^b+2*p^(b-1)+3*p^(b-2) < t ∧ t < p^b+3*p^(b-1)) := by
  have hp0 := hp.pos
  have hp3 : ¬3 ∣ p^b := fun hd => by
    have := hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd);omega
  have ht3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  obtain ⟨w,hw⟩ := (hp.odd_of_ne_two (by omega)).pow (n:=b)
  obtain ⟨z,hz⟩ := (by decide : Odd 3).pow (n:=k+1)
  have hm' : p ≤ p^m := Nat.le_of_dvd (by positivity) (dvd_pow_self _ hm.ne')
  rcases lt_or_gt_of_ne (show 3^(k+1) ≠ p^b from fun h => hp3 (h ▸ ht3)) with h|h
  · left
    have h1 : 3^(k+1)+2 ≤ p^b := by omega
    have h2 : p^(b-1+m+1)=p^b*p^m := by rw [← pow_add,show b-1+m+1=b+m by omega]
    have hh := size_left (j:=b-1+m) (m:=m) (k:=k) hp hp'
      (by rw [h2];nlinarith [Nat.mul_le_mul_right (p^m) h1])
      (by rw [h2];nlinarith [Nat.mul_lt_mul_of_pos_right hl (by positivity : 0 < p^m)])
      (Nat.pow_le_pow_right hp0 (by omega))
      (by rw [show b-1+m+1+m=b+2*m by omega];exact he)
    rw [h2,pow_add p (b-1)] at hh
    have hc := band_cancel (by positivity : 0 < p^m) hh.1 hh.2
    exact ⟨lt_of_le_of_ne hc.1 (fun h => hp.not_dvd_one (by
      have ht' : p ∣ 3^(k+1) := (Nat.dvd_add_left (dvd_mul_of_dvd_right
        (dvd_pow_self p (by omega : b-1 ≠ 0)) 2)).mp (h.symm ▸ dvd_pow_self p (by omega : b ≠ 0))
      have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow ht')
      omega)),hc.2⟩
  right
  have h1 : p^b+2 ≤ 3^(k+1) := by omega
  have h2 : p^2 ≤ 3^(k+1) := (Nat.pow_le_pow_right hp0 (by omega : 2 ≤ b)).trans h.le
  have hh := size_right (j:=m-1) (m:=b+m) (k:=k) hp hp'
    (by rw [Nat.sub_add_cancel hm,pow_add p b];nlinarith [Nat.mul_le_mul_right (p^m) h1])
    (by rw [Nat.sub_add_cancel hm,pow_add p b];nlinarith [Nat.mul_lt_mul_of_pos_right hu (by positivity : 0 < p^m)])
    (h2.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by rw [show m-1+1+(b+m)=b+2*m by omega];exact he)
  rw [Nat.sub_add_cancel hm,pow_add p b,
    show p^m=p*p^(m-1) by rw [← pow_succ',Nat.sub_add_cancel hm],
    ← mul_assoc (3^(k+1)) p,← mul_assoc (p^b) p] at hh
  have hc := band_cancel (by positivity : 0 < p^(m-1)) hh.1 hh.2
  exact band_above hp' hb hc.1 hc.2
#print axioms pure_band
