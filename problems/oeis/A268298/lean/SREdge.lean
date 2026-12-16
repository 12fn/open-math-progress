import SRQDigit
open Finset OMA.S_oeis_a268298
namespace A268298

lemma semi_lucas_check {p q t k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (ht : t=3^(k+1)) (hpq : p<q) (hl : l.Prime) (he : a (3^k*(p*q))=1) :
    0 ≡ lucasG l (t*q) p + lucasG l (t*p) q + lucasG l t (p*q) [ZMOD (l:ℤ)] := by
  have h := semi_variable (k:=k) hp hq (by omega) (by omega) hpq
  rw [← ht,he,sub_self] at h
  rw [h]
  exact ((lucasG_mod hl _ _).add (lucasG_mod hl _ _)).add (lucasG_mod hl _ _)

lemma sr_edge :
    ¬ 0 ≡ lucasG 11 (243*64879) 311 + lucasG 11 (243*311) 64879 +
      lucasG 11 243 (311*64879) [ZMOD (11:ℤ)] := by
  decide +kernel

lemma sr_div_cases {p q t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 20 ≤ p)
    (ht : t=3^(k+1)) (hpq : p<q) (htp : t<p) (he : a (3^k*(p*q))=1) :
    2*t*p < 3*q ∧ 2*q < 3*(t*p) ∧
    ((q+1<t*p ∧ (q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p+1)+(p-1)*(t-1)) ∨
     (t*p+1<q ∧ (q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p-1)+(p-1)*(t-1))) := by
  have hw := (semiprime_window hp hq hp5 hpq he).2
  rw [←ht] at hw
  have h : 2*t*p < 3*q ∧ 2*q < 3*(t*p) := hw.resolve_left (by intro hf;nlinarith [hf.1])
  refine ⟨h.1,h.2,?_⟩
  have hn : t*p ≠ q := by
    intro heq
    have h1 : p ∣ q := heq ▸ dvd_mul_left p t
    exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
  have ho := ((show Odd t by rw [ht];exact (by decide : Odd 3).pow).mul
    (hp.odd_of_ne_two (by omega)))
  obtain ⟨x,hx⟩ := ho
  obtain ⟨y,hy⟩ := hq.odd_of_ne_two (by omega)
  rcases (show q+1<t*p ∨ t*p+1<q by omega) with ha|ha
  · exact .inl ⟨ha,variable_plus hp hq (by omega) (by omega) hpq k ht (by omega) ha (by nlinarith) he⟩
  · exact .inr ⟨ha,variable_cubic hp hq (by omega) (by omega) hpq k ht ha he⟩
