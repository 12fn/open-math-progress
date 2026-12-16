import FourthBand
open Finset OMA.S_oeis_a268298
namespace A268298

lemma digit_multiple {p t : ℕ} (hp : 0 < p) (hd : p ∣ t+t/p) :
    ∃ j : ℕ, t+(p-1)*(t%p)=p^2*j ∧ t ≤ p^2*j ∧ p^2*j < t+p^2 := by
  have h1 := Nat.mod_add_div t p
  have h2 := Nat.mod_lt t hp
  have hh : p ∣ t%p+t/p := (Nat.dvd_add_left (dvd_mul_right p (t/p))).mp (by
    rw [add_right_comm,h1];exact hd)
  obtain ⟨j,hj⟩ := hh
  have h : t+(p-1)*(t%p)=p^2*j := by
    rw [Nat.sub_mul,one_mul]
    have : t%p ≤ p*(t%p) := Nat.le_mul_of_pos_left _ hp
    nlinarith [Nat.sub_add_cancel this,congrArg (p * ·) hj]
  exact ⟨j,h,by omega,by nlinarith [Nat.mul_lt_mul_of_pos_left h2 hp,Nat.mul_le_mul_right (t%p) (Nat.sub_le p 1)]⟩

lemma odd_band_low {p t : ℕ} (hp : 256 ≤ p) (hu : t+2*p^2<p^3)
    (hl : 2*p^3<2*t+5*p^2) : ¬p^2 ∣ t-1 ∧ (p-1)^3<t := by
  have hh : 256*p^2 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
  constructor
  · rintro ⟨j,hj⟩
    have h : j+2 < p := by
      apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
      rw [mul_add,← show p^3=p^2*p by ring]
      omega
    have := Nat.mul_le_mul_left (p^2) h
    rw [Nat.mul_succ,mul_add,← show p^3=p^2*p by ring] at this
    nlinarith [show t=1+p^2*j by omega]
  have h : p^3+3*p=(p-1)^3+3*p^2+1 := by
    have hh : p-1+1=p := by omega
    generalize p-1=x at hh ⊢
    rw [← hh]
    ring
  nlinarith

lemma odd_band_high {p t : ℕ} (hp : 256 ≤ p) (ho : Odd p) (ht : Odd t)
    (hl : p^3+2*p^2+3*p<t) (hu : t<p^3+3*p^2) :
    ¬p^2 ∣ t-1 ∧ ¬p ∣ t+t/p := by
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := ht
  constructor
  · rintro ⟨j,hj⟩
    have h : p+2<j := by
      apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
      rw [mul_add,← show p^3=p^2*p by ring]
      omega
    have := Nat.mul_le_mul_left (p^2) h
    rw [Nat.mul_succ,mul_add,← show p^3=p^2*p by ring] at this
    omega
  intro hd
  obtain ⟨j,hj,h1,h2⟩ := digit_multiple (by omega : 0 < p) hd
  have h3 : p+2 < j := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h4 : j < p+4 := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h5 : j=2*(a+2) := by omega
  rw [show p-1=2*a by omega,h5, mul_assoc, mul_left_comm (p^2) 2] at hj
  omega
#print axioms odd_band_high

lemma low_digit_divisor {p t : ℕ} (hp : 256 ≤ p) (hu : t+2*p^2<p^3)
    (hl : 2*p^3<2*t+5*p^2) (hd : p ∣ t+t/p) : p-1 ∣ t+1 := by
  obtain ⟨j,hj,h1,h2⟩ := digit_multiple (by omega : 0 < p) hd
  have h3 : p < j+3 := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h4 : j+1 < p := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h5 : p=j+2 := by omega
  have h6 : p-1 ∣ p^2*j+1 := by
    rw [h5,show j+2-1=j+1 by omega]
    exact ⟨j^2+3*j+1,by ring⟩
  apply (Nat.dvd_add_left (dvd_mul_right (p-1) (t%p))).mp
  rwa [add_right_comm,hj]
#print axioms low_digit_divisor

theorem odd_near_three {p s k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hs : 2 ≤ s)
    (hl : 2*p^3 < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^3)
    (he : a (3^k*p^(2*s+1))=1) :
    let t := 3^(k+1)
    (p-1)^3<t ∧ t+2*p^2<p^3 ∧ 2*p^3<2*t+5*p^2 ∧ p ≡ 2 [MOD 3] ∧
      p-1 ∣ t+1 ∧ ¬3 ∣ k+1 ∧ p ∣ t+t/p := by
  have ho := hp.odd_of_ne_two (by omega)
  have hto := (by decide : Odd 3).pow (n:=k+1)
  have hw := pure_band hp hp' (by decide : 3 ≤ 3) (by omega : 0 < s-1) hl hu
    (by rwa [show 3+2*(s-1)=2*s+1 by omega])
  have hv (hn : ¬p^2 ∣ 3^(k+1)-1) : p ∣ 3^(k+1)+3^(k+1)/p := by
    rcases (pure_odd_obstruction hp (by omega) (by omega) (by omega : 0 < s) he).2 with h|⟨v,hv,_⟩
    · exact h.1
    exact (hn ((pow_dvd_pow _ hs).trans ⟨v,hv⟩)).elim
  rcases hw with ⟨h1,h2⟩|⟨h1,h2⟩
  · change 3^(k+1)+2*p^2<p^3 at h1
    change 2*p^3<2*3^(k+1)+5*p^2 at h2
    obtain ⟨hn,ht⟩ := odd_band_low hp' h1 h2
    have hd := low_digit_divisor hp' h1 h2 (hv hn)
    refine ⟨ht,h1,h2,?_,hd,?_,hv hn⟩
    · rcases three_classes hp (by omega) with hc|hc
      · have h3 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
        have h3' := h3.trans hd
        exact (Nat.prime_three.not_dvd_one ((Nat.dvd_add_right
          (dvd_pow_self _ (by omega : k+1 ≠ 0))).mp h3')).elim
      exact hc
    · rintro ⟨u,hu⟩
      rw [hu,mul_comm 3 u,pow_mul] at ht h1
      have h3 : 3^u<p := lt_of_not_ge (fun h => by have := Nat.pow_le_pow_left h 3;omega)
      exact ht.not_ge (Nat.pow_le_pow_left (by omega) _)
  have h := odd_band_high hp' ho hto (by simpa using h1) h2
  exact (h.2 (hv h.1)).elim
#print axioms odd_near_three
