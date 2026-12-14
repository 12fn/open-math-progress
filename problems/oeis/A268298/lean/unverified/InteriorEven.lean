import Sixth
open Finset OMA.S_oeis_a268298
namespace A268298

theorem even_second_digit {p k s v : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 3 ≤ s)
    (ht : 3^(k+1) < p^(2*s-1)) (hv : 3^(k+1)=1+p^s*v)
    (he : a (3^k*p^(2*s))=1) : v+1 ≡ p [MOD p^2] := by
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  have ho := hp.odd_of_ne_two (by omega)
  have ht0 : 1 < 3^(k+1) := one_lt_pow₀ (by decide : 1 < 3) (by omega)
  have ht2 : p^2 < 3^(k+1) := by
    have h : 0 < v := by by_contra! h;rw [show v=0 by omega,mul_zero] at hv;omega
    have := Nat.pow_le_pow_right hp0 (by omega : 2 ≤ s)
    have := Nat.le_mul_of_pos_right (p^s) h
    omega
  have hv' : v ≤ p^s := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < p^s)).mp
    rw [← pow_add,← two_mul]
    have := Nat.pow_le_pow_right hp0 (Nat.sub_le (2*s) 1)
    omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hv'
  have hw' : p^s*w+3^(k+1)=p^(2*s)+1 := by rw [two_mul,pow_add p,hv,hw];ring
  have h1 := even_top_congr hp hp3 (by omega) hs ht2 hw' he
  have h2 : F (p^(2*s)-1) (p^s*w) = F (p^(2*s)-1) (3^(k+1)) := by
    have hodd : Odd (p^s*w) := by
      obtain ⟨a,ha⟩ := ho.pow (n:=2*s)
      obtain ⟨b,hb⟩ := (by decide : Odd 3).pow (n:=k+1)
      exact ⟨a-b,by omega⟩
    have hw0 : 0 < p^s*w := by obtain ⟨j,hj⟩ := hodd;omega
    rw [F_odd _ hodd,F_odd _ ((by decide : Odd 3).pow (n:=k+1)),
      Nat.choose_symm_of_eq_add (show p^(2*s)-1=p^s*w-1+(3^(k+1)-1) by omega)]
  have h3 := alt_many (d:=p^(2*s)-1) (b:=2*s-1) (m:=1) hp
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s),Nat.sub_add_cancel (Nat.one_le_pow (2*s) p hp0)])
    (by omega : 3^(k+1)-1 < p^(2*s-1))
  rw [h2] at h1
  have h4 := h1.symm.trans h3
  obtain ⟨z,hz⟩ := h4.dvd
  have hvw : (p:ℤ)^2 ∣ (v:ℤ)+w := by
    exact_mod_cast (show p^2 ∣ v+w by rw [← hw];exact pow_dvd_pow _ (by omega))
  obtain ⟨y,hy⟩ := hvw
  suffices h : (v:ℤ)+1 ≡ p [ZMOD (p:ℤ)^2] by exact_mod_cast h
  rw [Int.modEq_iff_dvd]
  refine ⟨-(1-(p:ℤ))*z-y+w,?_⟩
  linear_combination -(1-(p:ℤ))*hz-hy
#print axioms even_second_digit

lemma even_middle_exclude {p k s m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 4 ≤ s) (hm : 2*s=s+2+2*m)
    (hl : 2*p^(s+2)<3*3^(k+1)) (hu : 2*3^(k+1)<3*p^(s+2))
    (he : a (3^k*p^(2*s))=1) : False := by
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  have hs0 : 0 < p^s := by positivity
  have ht : 3^(k+1)<p^(2*s-1) := by
    have h1 := Nat.pow_le_pow_right hp0 (by omega : s+2+1 ≤ 2*s-1)
    rw [pow_succ] at h1
    nlinarith [Nat.mul_le_mul_left (p^(s+2)) hp']
  obtain ⟨v,hv,_,_,_⟩ := pure_even_obstruction hp hp3 (by omega) (by omega : 0 < s) he
  have hd := even_second_digit hp hp3 (by omega) ht hv he
  rw [pow_add p s 2] at hl hu
  have hv1 : p < v+1 := by
    by_contra! h
    have hh : 3*(v+1) ≤ 2*p^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  have hv2 : v+1 < p+2*p^2 := by
    by_contra! h
    have hh : 3*p^2 ≤ 2*v := by nlinarith
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hv1.le).mp hd.symm
  have hj1 : j=1 := by
    rcases lt_trichotomy j 1 with h|h|h
    · rw [show j=0 by omega,mul_zero] at hj;omega
    · exact h
    have := Nat.mul_le_mul_left (p^2) h
    omega
  rw [hj1,mul_one] at hj
  have hv' : v+1=p^2+p := by omega
  have h1 : 3^(k+1)+p^s=1+p^(s+2)+p^(s+1) := by
    rw [pow_add p s 2,pow_succ p s,hv]
    linear_combination (norm:=ring) p^s*hv'
  have h2 : 3^(k+1) ≥ p^(s+2)+2*p := by
    rw [pow_succ p s] at h1
    have := Nat.pow_le_pow_right hp0 (by omega : 1 ≤ s)
    rw [pow_one] at this
    nlinarith
  have h3 : 3^(k+1)*p+p*2 ≤ p^(s+2)*p+3^(k+1) := by
    have hh := congrArg (· * p) h1
    have hs1 : p^(s+1)*p=p^(s+2) := (pow_succ _ _).symm
    nlinarith
  apply near_right (j:=m-1) (m:=s+2+m) (k:=k) hp (by omega) _ _
    (by rw [show m-1+1+(s+2+m)=2*s by omega];exact he)
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m),pow_add p (s+2)]
    have := Nat.mul_le_mul_right (p^m) h2
    nlinarith [Nat.le_mul_of_pos_right (2*p) (by positivity : 0 < p^m)]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m),pow_add p (s+2)]
  have hh : p^m=p*p^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [hh,← mul_assoc,← mul_assoc]
  have := Nat.mul_le_mul_right (p^(m-1)) h3
  nlinarith [Nat.le_mul_of_pos_right (p*2) (by positivity : 0 < p^(m-1))]
#print axioms even_middle_exclude
