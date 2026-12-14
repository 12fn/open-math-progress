import Larger
open Finset OMA.S_oeis_a268298
namespace A268298

lemma odd_after {k M f g : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M) (hf : 3 ≤ f) (hg : 0 < g)
    (heq : f*g=M) (hl : 3*f ≤ 2*(3^(k+1)*g)) (he : a (3^k*M)=1) :
    ∃ x y : ℕ, x*y=M ∧ f < x ∧ f < 8*(3^(k+1)*y) := by
  let t := 3^(k+1)
  have ht : 3 ∣ t := dvd_pow_self _ (by omega)
  have h1 : f < t*g := by dsimp [t];omega
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < f) hg heq
    (min_eq_right h1.le) (by rw [← heq];ring) hf hl
  have hh := cross_sign ho ((show Odd 3 by decide).pow) ht h3 hx (by omega : 1 < f) hxy heq hn
  have hx' : t*y < x := hh.resolve_left (fun h => h1.not_gt h.2) |>.2
  have hfx : f < x := by
    by_contra! h
    have hy' := (Nat.mul_le_mul_left_iff (by omega : 0 < f)).mp
      (show f*g ≤ f*y by rw [heq,← hxy];exact Nat.mul_le_mul_right _ h)
    have := Nat.mul_le_mul_left t hy'
    omega
  have h2 := hb.trans_le (min_le_left _ _)
  have h3' := cutoff_bound (l:=3^(k+1)*g) hf
  exact ⟨x,y,hxy,hfx,by dsimp [t] at *;omega⟩

lemma odd_before {k M f g : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M) (hf : 1 < f) (hg : 0 < g)
    (heq : f*g=M) (hl : 3*(3^(k+1)*g) ≤ 2*f) (he : a (3^k*M)=1) :
    ∃ x y : ℕ, x*y=M ∧ x < f ∧ 3^(k+1)*g < 8*x := by
  let t := 3^(k+1)
  have ht : 3 ∣ t := dvd_pow_self _ (by omega)
  have ht3 : 3 ≤ t := Nat.le_of_dvd (by dsimp [t];positivity) ht
  have hd := ht3.trans (Nat.le_mul_of_pos_right t hg)
  have h1 : t*g < f := by change 3*(t*g) ≤ 2*f at hl;omega
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he hf hg heq
    (min_eq_left h1.le) (by rw [← heq];ring) hd hl
  have hh := cross_sign ho ((show Odd 3 by decide).pow) ht h3 hx hf hxy heq hn
  have hx' : x < t*y := hh.resolve_right (fun h => h1.not_gt h.1) |>.1
  have hfx : x < f := by
    by_contra! h
    have hy' := (Nat.mul_le_mul_left_iff (by omega : 0 < f)).mp
      (show f*y ≤ f*g by rw [heq,← hxy];exact Nat.mul_le_mul_right _ h)
    have := Nat.mul_le_mul_left t hy'
    omega
  have h2 := hb.trans_le (min_le_right _ _)
  have h3' := cutoff_bound (l:=f) hd
  exact ⟨x,y,hxy,hfx,by dsimp [t] at *;omega⟩
#print axioms odd_before

lemma before_qpow {p q x y r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (heq : x*y=q*p^r) (hx : x < q*p^s) : x ≤ p^s := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  rcases hq.dvd_or_dvd (show q ∣ x*y by rw [heq];exact dvd_mul_right _ _) with hd|hd
  · obtain ⟨z,rfl⟩ := hd
    rw [mul_assoc] at heq
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp
      (show z ∣ p^r from ⟨y,(Nat.mul_left_cancel hq0 heq).symm⟩)
    have hi : i < s := by
      by_contra! hh
      exact hx.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 hh))
    exact (Nat.mul_le_mul_right _ hqp.le).trans
      (by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 hi)
  · obtain ⟨z,rfl⟩ := hd
    rw [mul_left_comm] at heq
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp
      (show x ∣ p^r from ⟨z,(Nat.mul_left_cancel hq0 heq).symm⟩)
    by_cases h : i ≤ s
    · exact Nat.pow_le_pow_right hp0 h
    have hh := Nat.pow_le_pow_right hp0 (by omega : s+1 ≤ i)
    rw [pow_succ'] at hh
    exact (hx.not_ge ((Nat.mul_le_mul_right _ hqp.le).trans hh)).elim

lemma odd_two_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q < p) (r : ℕ) : Odd (q*p^r) ∧ ¬3 ∣ q*p^r := by
  refine ⟨(hq.odd_of_ne_two (by omega)).mul ((hp.odd_of_ne_two (by omega)).pow),?_⟩
  intro h
  rcases Nat.prime_three.dvd_or_dvd h with h|h
  · have := (hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide);omega
  have := (hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h)).resolve_left (by decide)
  omega

theorem mixed_even_gap {k q p : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (ht : 8 ≤ 3^(k+1)) (hu : 3*3^(k+1) ≤ 2*q) (s : ℕ) :
    a (3^k*(q*p^(2*s))) ≠ 1 := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  obtain ⟨ho,h3⟩ := odd_two_prime hp hq (by omega) hqp (2*s)
  have hh : q*p^s*p^s=q*p^(2*s) := by rw [mul_assoc,← pow_add,two_mul]
  have hf : 1 < q*p^s := hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  intro he
  obtain ⟨x,y,hxy,hx,hlt⟩ := odd_before ho h3 hf (by positivity) hh
    (by nlinarith [Nat.mul_le_mul_right (p^s) hu]) he
  have h := before_qpow hp hq hqp hxy hx
  have := Nat.mul_le_mul_right (p^s) ht
  omega
#print axioms mixed_even_gap

lemma mixed_odd_gap {k q p s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q < p) (ht : 8*3^(k+1) ≤ p) (hu : 3*p ≤ 2*(3^(k+1)*q)) :
    a (3^k*(q*p^(2*s+1))) ≠ 1 := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  obtain ⟨ho,h3⟩ := odd_two_prime hp hq hq5 hqp (2*s+1)
  have hh : p^(s+1)*(q*p^s)=q*p^(2*s+1) := by
    rw [mul_left_comm,← pow_add,show s+1+s=2*s+1 by omega]
  have hf : 3 ≤ p^(s+1) := le_trans (by omega : 3 ≤ p)
    (Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega)))
  intro he
  obtain ⟨x,y,hxy,hx,hlt⟩ := odd_after ho h3 hf (by positivity) hh
    (by rw [pow_succ];nlinarith [Nat.mul_le_mul_right (p^s) hu]) he
  have hy : y < q*p^s := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_lt_of_le hx h (lt_of_lt_of_le (by positivity : 0 < q*p^s) h)).ne (hh.trans hxy.symm)
  have h := before_qpow hp hq hqp ((mul_comm y x).trans hxy) hy
  rw [pow_succ,mul_comm (p^s),← mul_assoc] at hlt
  exact hlt.not_ge (Nat.mul_le_mul ht h)
#print axioms mixed_odd_gap

lemma narrow_even_not_dvd {p n : ℕ} (hp : Odd p) (hn : Even n) (h1 : 0 < n)
    (h2 : n < 2*p) : ¬p ∣ n := by
  rintro ⟨w,rfl⟩
  have hw : w < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  interval_cases w
  · rw [mul_zero] at h1;omega
  rw [mul_one] at hn
  exact Nat.not_even_iff_odd.mpr hp hn

theorem mixed_odd_large {k q p s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q < p) (ht : 8*3^(k+1) ≤ p) (hs : 0 < s) :
    a (3^k*(q*p^(2*s+1))) ≠ 1 := by
  let t : ℕ := 3^(k+1)
  have hto : Odd t := (show Odd 3 by decide).pow
  have hpo := hp.odd_of_ne_two (by omega)
  have hqo := hq.odd_of_ne_two (by omega)
  have hto' := hto.mul hqo
  change 8*t ≤ p at ht
  have htp : t < p := by have := hto.pos;omega
  intro he
  have hh := prime_mixed_odd hp hq (by omega) htp hqp hs he
  have hx : 2*(t*q) < 3*p :=
    lt_of_not_ge (fun hu => mixed_odd_gap hp hq hq5 hqp ht hu he)
  have h1 : p < t*q := hh.1
  have h2 : t*q/p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h3 : Even (t*q-1) := by obtain ⟨n,hn⟩ := hto';exact ⟨n,by omega⟩
  rcases hh.2 with hd|⟨v,hv,_⟩
  · change (p:ℤ) ∣ (t:ℤ)*q+↑(t*q/p)+t-q at hd
    rw [h2] at hd
    have hqle : q ≤ t*q+1+t := by omega
    have h4 : p ∣ t*q+1+t-q := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub hqle,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
      exact hd
    apply narrow_even_not_dvd hpo _ (by omega) (by omega) h4
    obtain ⟨u,hu⟩ := hto
    obtain ⟨w,hw⟩ := hqo
    obtain ⟨z,hz⟩ := hto'
    exact ⟨z+u+1-w,by omega⟩
  have hd : p ∣ t*q-1 := (dvd_pow_self p hs.ne').trans ⟨v,hv⟩
  exact narrow_even_not_dvd hpo h3 (by omega) (by omega) hd
#print axioms mixed_odd_large
