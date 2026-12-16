import Mixed
open Finset OMA.S_oeis_a268298
namespace A268298

lemma central_prime {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    2*central 3 q = -(q:ℤ)*(q-4)*(q+1) := by
  rw [central,prime_anti hq (fun f g => D (3*g) f - D f (3*g)),mul_one]
  have hq3 := Nat.descFactorial_eq_factorial_mul_choose q 3
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one,
    show Nat.factorial 3=6 by decide] at hq3
  have h : ((q:ℤ)-2)*(((q:ℤ)-1)*q)=6*(q.choose 3:ℤ) := by
    rw [← Nat.cast_ofNat (R:=ℤ) (n:=2),← Nat.cast_one (R:=ℤ),
      ← Nat.cast_sub (by omega : 2 ≤ q),← Nat.cast_sub (by omega : 1 ≤ q)]
    exact_mod_cast hq3
  simp only [D,Nat.choose_eq_zero_of_lt (by omega : 1 < 3*q),
    Nat.choose_eq_zero_of_lt (by omega : 3 < q),Nat.choose_one_right,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,mul_zero]
  norm_num
  linear_combination h

lemma central_unit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p) :
    ¬(p:ℤ) ∣ central 3 q := by
  have hpp : q+1 < p := by
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
    omega
  intro h
  have hh := dvd_mul_of_dvd_right h 2
  rw [central_prime hq hq5,neg_mul,neg_mul,dvd_neg,← Nat.cast_ofNat (R:=ℤ) (n:=4),
    ← Nat.cast_sub (by omega : 4 ≤ q)] at hh
  have hd : p ∣ q*(q-4)*(q+1) := by exact_mod_cast hh
  rw [hp.dvd_mul,hp.dvd_mul] at hd
  rcases hd with (h|h)|h <;> exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h

lemma pair_v {p q v s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p)
    (hs : 0 < s) (he : 3*q-1=p^s*v) : v=2 ∧ 3*q=2*p+1 := by
  have hp0 := hp.pos
  have hv : 0 < v := by by_contra! hh;rw [show v=0 by omega,mul_zero] at he;omega
  have hs1 : s=1 := by
    by_contra h
    have h1 := Nat.pow_le_pow_right hp0 (by omega : 2 ≤ s)
    have h2 := Nat.le_mul_of_pos_right (p^s) hv
    nlinarith [show p^s*v+1=3*q by omega]
  rw [hs1,pow_one] at he
  have hv3 : v < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨w,hw⟩ := hq.odd_of_ne_two (by omega)
  interval_cases v <;> simp only [mul_one,mul_comm p 2] at he <;> omega
#print axioms central_unit
#print axioms pair_v

lemma mixed_even_done {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p)
    (hs : 0 < s) : a (q*p^(2*s)) ≠ 1 := by
  intro he
  have hh := prime_mixed_even (k:=0) hp hq (by omega) (by norm_num;omega) hqp hs (by simpa using he)
  simp only [zero_add,pow_one] at hh
  obtain ⟨v,hv,hd⟩ := hh.resolve_left (central_unit hp hq hq5 hqp)
  obtain ⟨rfl,heq⟩ := pair_v hp hq hq5 hqp hs hv
  rw [Nat.cast_ofNat,central_prime hq hq5] at hd
  have hx : 3*(q:ℤ) ≡ 1 [ZMOD (p:ℤ)] := by
    rw [show 3*(q:ℤ)=2*p+1 by exact_mod_cast heq,Int.modEq_iff_dvd]
    convert! dvd_neg.mpr (dvd_mul_left (p:ℤ) 2) using 1
    ring
  have hy := ((hx.neg.mul (hx.sub (Int.ModEq.refl 12))).mul
    (hx.add (Int.ModEq.refl 3))).add (Int.ModEq.refl 27)
  have hw : (p:ℤ) ∣ 71 := by
    rw [← Int.modEq_zero_iff_dvd]
    apply Int.ModEq.trans (by convert! hy.symm using 1)
    rw [Int.modEq_zero_iff_dvd]
    convert! dvd_mul_of_dvd_right hd 27 using 1
    ring
  have hw' : p ∣ 71 := by exact_mod_cast hw
  have := ((show Nat.Prime 71 by decide).eq_one_or_self_of_dvd p hw').resolve_left hp.ne_one
  omega
#print axioms mixed_even_done

lemma odd_unit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p) (hlt : p < 3*q) :
    ¬(p:ℤ) ∣ 3*q+↑(3*q/p:ℕ)+3-q := by
  intro h
  rw [show (3:ℤ)*q+↑(3*q/p:ℕ)+3-q=2*q+3+↑(3*q/p:ℕ) by ring] at h
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨n,hn⟩ := hq.odd_of_ne_two (by omega)
  have hd : p ∣ 2*q+3+3*q/p := by exact_mod_cast h
  obtain ⟨m,hm⟩ := hd
  have h1 : (3*q/p=1 ∧ 3*q<2*p) ∨ (3*q/p=2 ∧ 2*p≤3*q) := by
    by_cases hh : 3*q<2*p
    · exact Or.inl ⟨Nat.div_eq_of_lt_le (by omega) (by omega),hh⟩
    exact Or.inr ⟨Nat.div_eq_of_lt_le (by omega) (by omega),by omega⟩
  have hm3 : m < 3 := by
    by_contra! h3
    have := Nat.mul_le_mul_left p h3
    omega
  interval_cases m <;> simp only [mul_zero,mul_one,mul_comm p 2] at hm <;> rcases h1 with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1] at hm <;> omega

lemma mixed_odd_done {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p)
    (hs : 0 < s) : a (q*p^(2*s+1)) ≠ 1 := by
  intro he
  have hh := prime_mixed_odd (k:=0) hp hq (by omega) (by norm_num;omega) hqp hs (by simpa using he)
  simp only [zero_add,pow_one,Nat.cast_ofNat] at hh
  obtain ⟨v,hv,hd⟩ := hh.2.resolve_left (odd_unit hp hq hq5 hqp hh.1)
  obtain ⟨rfl,heq⟩ := pair_v hp hq hq5 hqp hs hv
  rw [show 3*q/p=2 by exact Nat.div_eq_of_lt_le (by omega) (by omega)] at hd
  have hd' : p ∣ 4*q+11 := by
    suffices (p:ℤ) ∣ 4*q+11 by exact_mod_cast this
    push_cast at hd
    convert! hd using 1
    ring
  have h37 : p ∣ 37 := by
    have h1 := dvd_mul_of_dvd_right hd' 3
    rw [show 3*(4*q+11)=8*p+37 by omega] at h1
    exact (Nat.dvd_add_right (dvd_mul_left p 8)).mp h1
  have := ((show Nat.Prime 37 by decide).eq_one_or_self_of_dvd p h37).resolve_left hp.ne_one
  rw [show q=25 by omega] at hq
  exact (by decide : ¬Nat.Prime 25) hq
#print axioms mixed_odd_done

theorem larger_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hqp : q < p) (r : ℕ) :
    a (q*p^r) ≠ 1 := by
  by_cases hq2 : q=2
  · subst q;exact twice_prime_power hp hp3 r
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    obtain ⟨v,hv⟩ := hq.odd_of_ne_two hq2
    omega
  by_cases hr : r < 2
  · interval_cases r
    · simpa using prime_cofactor hq hq3 0
    rw [pow_one];exact semiprime hq hp hq3 hp3 hqp
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · rw [hs,← two_mul];exact mixed_even_done hp hq hq5 hqp (by omega)
  rw [hs];exact mixed_odd_done hp hq hq5 hqp (by omega)
#print axioms larger_power
