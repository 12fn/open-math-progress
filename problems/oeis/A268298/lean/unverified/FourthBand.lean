import Band
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fourth_band_arith {p s v t e : ℕ} (hp : 256 ≤ p) (hs : 6 ≤ s)
    (hv : t=1+p^s*v) (he : e ≤ 1) (hmod : v+1 ≡ p+p^2*e [MOD p^3])
    (hl : 2*p^(s+4)<3*t)
    (h : (t+2*p^(s+3)<p^(s+4) ∧ 2*p^(s+4)<2*t+5*p^(s+3)) ∨
      (p^(s+4)+2*p^(s+3)+3*p^(s+2)<t ∧ t<p^(s+4)+3*p^(s+3))) : False := by
  have hp0 : 0 < p := by omega
  have hps := Nat.pow_le_pow_right hp0 (by omega : 1 ≤ s)
  rw [pow_one] at hps
  have hy : p+p^2*e ≤ 2*p^2 := by nlinarith [Nat.mul_le_mul_left (p^2) he]
  have hp2 : 256*p^2 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
  have hp3 : 256*p^3 ≤ p^4 := by nlinarith [Nat.mul_le_mul_right (p^3) hp]
  rw [pow_add p s 4] at hl h
  rw [pow_add p s 3,pow_add p s 2] at h
  have hv1 : p+p^2*e < v+1 := by
    by_contra! h
    have hh : 3*(v+1) ≤ 2*p^4 := by omega
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hv1.le).mp hmod.symm
  have hje : v+1=p+p^2*e+p^3*j := by omega
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have h3 : v+2*p^3 < p^4 := by
      apply (Nat.mul_lt_mul_left (by omega : 0 < p^s)).mp
      nlinarith
    have h4 : 2*p^4 ≤ 2*v+5*p^3 := by
      by_contra! hh
      nlinarith [Nat.mul_le_mul_left (p^s) hh]
    have hj2 : j+2<p := by
      apply (Nat.mul_lt_mul_left (by positivity : 0 < p^3)).mp
      rw [mul_add,← show p^4=p^3*p by ring]
      omega
    have := Nat.mul_le_mul_left (p^3) hj2
    rw [Nat.mul_succ, mul_add,← show p^4=p^3*p by ring] at this
    omega
  have h3 : p^4+2*p^3+3*p^2 ≤ v := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < p^s)).mp
    nlinarith
  have h4 : v < p^4+3*p^3 := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < p^s)).mp
    nlinarith
  have hj2 : p+2<j := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^3)).mp
    rw [mul_add,← show p^4=p^3*p by ring];omega
  have := Nat.mul_le_mul_left (p^3) hj2
  rw [Nat.mul_succ,mul_add,← show p^4=p^3*p by ring] at this
  omega
#print axioms fourth_band_arith

theorem even_refined_four {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (he : a (3^k*p^(2*s))=1) :
    6 ≤ s ∧ 16389 ≤ p ∧
    ∃ b m : ℕ, 2*s=b+2*m ∧ s+5 ≤ b ∧
      2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  obtain ⟨hs5,hp',b,m,hm,hb,hu,hl⟩ := even_refined hp hp3 hs he
  have hs6 : 6 ≤ s := by
    by_contra! hh
    rw [show s=5 by omega] at he
    exact cofactor_tenth hp hp3 k he
  refine ⟨hs6,hp',b,m,hm,?_,hu,hl⟩
  by_contra! hh
  rw [show b=s+4 by omega] at hu hl hm
  have ht : 3^(k+1) ≤ 2*p^(2*s-2) := by
    have := Nat.pow_le_pow_right hp.pos (by omega : s+4 ≤ 2*s-2)
    omega
  obtain ⟨v,hv,_,_,_⟩ := pure_even_obstruction hp hp3 (by omega) hs he
  obtain ⟨e,he',heq⟩ := even_third_residue hp hp3 hs5 ht hv he
  have h := pure_band hp (by omega) (by omega) (by omega : 0 < m) hl hu (by rwa [← hm])
  rw [show s+4-1=s+3 by omega,show s+4-2=s+2 by omega] at h
  exact fourth_band_arith (by omega) hs6 hv he' heq hl h
#print axioms even_refined_four
theorem cofactor_twelfth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^12) ≠ 1 := by
  intro he
  obtain ⟨_,hp',b,m,heq,hb,_,ht⟩ := even_refined_four (s:=6) hp hp3 (by decide) he
  rw [show b=12 by omega] at ht
  have ho := hp.odd_of_ne_two (by omega)
  have hm : 3^(k+1) < p^12 := (inner_endpoint (r:=10) hp hp3 (by omega) he).1
  have h9 : p^11 < 3^(k+1) := by
    nlinarith [Nat.mul_le_mul_right (p^11) hp',pow_pos hp.pos 11]
  rcases three_classes hp hp3 with hc|hc
  · have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    exact high_period_gap (a:=2) (r:=12) hp hp3 ho (by decide) h1 (fun _ _ => one_dvd _)
      (by decide) (by decide) (by decide) h9 hm he
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  exact high_power_gap (a:=1) (r:=12) hp hp3 ho (by decide) h1 h2
    (by decide) (by decide) (fun hh => (by decide : ¬3 ∣ 2^12+1)
      ((((hc.pow 12).add_right 1).dvd_iff (dvd_refl _)).mp hh)) h9 hm he
#print axioms cofactor_twelfth
