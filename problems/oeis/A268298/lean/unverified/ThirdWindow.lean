import ThirdDigit
open Finset OMA.S_oeis_a268298
namespace A268298

lemma even_third_residue {p k s v : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 5 ≤ s)
    (ht : 3^(k+1) ≤ 2*p^(2*s-2)) (hv : 3^(k+1)=1+p^s*v)
    (he : a (3^k*p^(2*s))=1) :
    ∃ e : ℕ, e ≤ 1 ∧ v+1 ≡ p+p^2*e [MOD p^3] := by
  let t := 3^(k+1)
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  have hp2 : p ≠ 2 := by omega
  have ht1 : 1 < 3^(k+1) := one_lt_pow₀ (by decide : 1 < 3) (by omega)
  have ht5 : p^5 < 3^(k+1) := by
    have h : 0 < v := by by_contra! h;rw [show v=0 by omega,mul_zero] at hv;omega
    have := Nat.pow_le_pow_right hp0 hs
    have := Nat.le_mul_of_pos_right (p^s) h
    omega
  have hd : p^5 ∣ 3^(k+1)-1 := (pow_dvd_pow p hs).trans ⟨v,by omega⟩
  have hi := inner_endpoint (r:=2*s-2) hp hp3 hp2 (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)])
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)] at hi
  have h := even_third hp (hp.odd_of_ne_two hp2) ht5 hd hs
  rw [hi.2] at h
  have heq := F_mul (by positivity : 0 < p^(2*s)) ht1
  change F (p^(2*s)) t * (↑(t-1) : ℤ) = -(↑(p^(2*s) : ℕ)*F (p^(2*s)-1) (t-1)) at heq
  have hv' : t-1=p^s*v := by unfold t;omega
  conv_lhs at heq => rw [hv',Nat.cast_mul,Nat.cast_pow]
  rw [Nat.cast_pow,two_mul,pow_add (p:ℤ)] at heq
  have h1 : F (p^(2*s)) t * (v:ℤ) = (p:ℤ)^s * (-F (p^(2*s)-1) (t-1)) := by
    apply mul_left_cancel₀ (by positivity : (p:ℤ)^s ≠ 0)
    rw [two_mul]
    linear_combination heq
  have hh := h.mul_right (v:ℤ)
  change F (p^(2*s)) t * (v:ℤ) ≡ _ [ZMOD _] at hh
  rw [h1,mul_assoc,pow_add (p:ℤ)] at hh
  have h2 := Int.ModEq.mul_left_cancel' (by positivity : (p:ℤ)^s ≠ 0) hh
  obtain ⟨e,he',h3⟩ := second_block (b:=2*s-2) hp (by unfold t;omega : 0 < t-1) (by unfold t;omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)] at h3
  obtain ⟨z,hz⟩ := (h3.neg.symm.trans h2).dvd
  refine ⟨e,he',?_⟩
  suffices h : (v:ℤ)+1 ≡ (p:ℤ)+p^2*e [ZMOD (p:ℤ)^3] by exact_mod_cast h
  rw [Int.modEq_iff_dvd]
  refine ⟨((p:ℤ)-1)*z-v+e,?_⟩
  linear_combination ((p:ℤ)-1)*hz
#print axioms even_third_residue

lemma middle_three_size {p t v e s : ℕ} (hp : 256 ≤ p) (hs : 5 ≤ s)
    (hv : t=1+p^s*v) (he : e ≤ 1) (hmod : v+1 ≡ p+p^2*e [MOD p^3])
    (hl : 2*p^(s+3)<3*t) (hu : 2*t<3*p^(s+3)) :
    p^(s+3)+2*p ≤ t ∧ t*p+2*p ≤ p^(s+3)*p+t := by
  have hp0 : 0 < p := by omega
  have hps := Nat.pow_le_pow_right hp0 (by omega : 1 ≤ s)
  rw [pow_one] at hps
  have he2 := Nat.mul_le_mul_left (p^2) he
  rw [pow_add p s 3] at hl hu ⊢
  have hv1 : p+p^2*e < v+1 := by
    by_contra! h
    have hh : 3*(v+1) ≤ 2*p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  have hv2 : v+1 < (p+p^2*e)+2*p^3 := by
    by_contra! h
    have hh : 3*p^3 ≤ 2*v := by nlinarith
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hv1.le).mp hmod.symm
  have hj1 : j=1 := by
    rcases lt_trichotomy j 1 with h|h|h
    · rw [show j=0 by omega,mul_zero] at hj;omega
    · exact h
    have := Nat.mul_le_mul_left (p^3) h
    omega
  rw [hj1,mul_one] at hj
  have hv' : v+1=p^3+p+p^2*e := by omega
  have h1 : p^3+2 ≤ v := by omega
  have h2 : v*p+3 ≤ p^3*p+v := by
    interval_cases e <;> nlinarith [congrArg (· * p) hv']
  constructor
  · nlinarith [Nat.mul_le_mul_left (p^s) h1]
  nlinarith [Nat.mul_le_mul_left (p^s) h2,congrArg (· * p) hv]
#print axioms middle_three_size

theorem even_middle_three {p k s m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 5 ≤ s) (hm : 2*s=s+3+2*m)
    (hl : 2*p^(s+3)<3*3^(k+1)) (hu : 2*3^(k+1)<3*p^(s+3))
    (he : a (3^k*p^(2*s))=1) : False := by
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  have ht : 3^(k+1) ≤ 2*p^(2*s-2) := by
    have := Nat.pow_le_pow_right hp0 (by omega : s+3 ≤ 2*s-2)
    omega
  obtain ⟨v,hv,_,_,_⟩ := pure_even_obstruction hp hp3 (by omega) (by omega : 0 < s) he
  obtain ⟨e,he',heq⟩ := even_third_residue hp hp3 hs ht hv he
  obtain ⟨h2,h3⟩ := middle_three_size (by omega) hs hv he' heq hl hu
  apply near_right (j:=m-1) (m:=s+3+m) (k:=k) hp (by omega) _ _
    (by rw [show m-1+1+(s+3+m)=2*s by omega];exact he)
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m),pow_add p (s+3)]
    have := Nat.mul_le_mul_right (p^m) h2
    nlinarith [Nat.le_mul_of_pos_right (2*p) (by positivity : 0 < p^m)]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m),pow_add p (s+3)]
  have hh : p^m=p*p^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [hh,← mul_assoc,← mul_assoc]
  have := Nat.mul_le_mul_right (p^(m-1)) h3
  nlinarith [Nat.le_mul_of_pos_right (2*p) (by positivity : 0 < p^(m-1))]
#print axioms even_middle_three
