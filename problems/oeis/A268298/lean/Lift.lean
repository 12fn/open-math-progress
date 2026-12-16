import Half
open Finset Polynomial OMA.S_oeis_a268298
namespace A268298

lemma choose_tail {p a x i : ℕ} (hp : p.Prime) (ho : Odd p)
    (hx : p^a ∣ x) (hi : 2 ≤ i) : p^(a+2) ∣ p^i*x.choose i := by
  by_cases h : a+2 ≤ i
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := ho;have := hp.two_le;omega
  have hbound (m : ℕ) : m+2 < p^(m+1) := by
    induction m with
    | zero => simp;omega
    | succ m ih => rw [pow_succ];nlinarith
  have hn : ¬p^(i-1) ∣ i := by
    intro hd
    have hl := Nat.le_of_dvd (by omega : 0 < i) hd
    have hu := hbound (i-2)
    rw [show i-2+1=i-1 by omega] at hu
    omega
  have hd : p^a ∣ i*x.choose i := by
    by_cases hx0 : x=0
    · simp [hx0,Nat.choose_eq_zero_of_lt (by omega : 0 < i)]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [mul_comm,← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left hx _
  have hv := prime_split_aux hp (i-1) (a+1-i) _ _ hn
    (by rw [show i-1+(a+1-i)=a by omega];exact hd : p^(i-1+(a+1-i)) ∣ i*x.choose i)
  rw [show a+2=i+(a+1-i+1) by omega,pow_add]
  exact mul_dvd_mul_left _ hv

lemma frob_err_zero {p : ℕ} (hp : p.Prime) (A : ℤ[X]) (y : ℕ) :
    (((X+1)^p-(X^p+1)) * expand ℤ p A).coeff (y*p) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  intro z hz
  have he := mem_antidiagonal.mp hz
  by_cases h : p ∣ z.2
  · have hd := (Nat.dvd_add_left h).mp (show p ∣ z.1+z.2 by rw [he];exact dvd_mul_left _ _)
    rw [coeff_sub,coeff_X_add_one_pow,coeff_add,coeff_X_pow,coeff_one]
    rcases eq_or_ne z.1 0 with ha|ha
    · simp [ha,hp.ne_zero.symm]
    rcases eq_or_ne z.1 p with hb|hb
    · simp [hb,hp.ne_zero]
    have hu := Nat.le_of_dvd (by omega : 0 < z.1) hd
    simp [ha,hb,Nat.choose_eq_zero_of_lt (by omega : p < z.1)]
  · rw [coeff_expand hp.pos,if_neg h,mul_zero]
#print axioms frob_err_zero

lemma choose_lift_strong {p x a : ℕ} (hp : p.Prime) (ho : Odd p) (hx : p^a ∣ x) (y : ℕ) :
    (↑((x*p).choose (y*p)) : ℤ) ≡ ↑(x.choose y) [ZMOD (p:ℤ)^(a+2)] := by
  have hh : (p:ℤ[X]) ∣ (X+1)^p - (X^p+1) := by
    rw [← map_natCast (C : ℤ →+* ℤ[X]), C_dvd_iff_dvd_coeff]
    intro j
    rw [coeff_sub, coeff_X_add_one_pow, coeff_add, coeff_X_pow, coeff_one]
    rcases lt_trichotomy j p with hj|rfl|hj
    · rcases eq_or_ne j 0 with rfl|h
      · simp [hp.ne_zero.symm]
      · simp only [if_neg hj.ne, if_neg h, add_zero, sub_zero]
        exact_mod_cast hp.dvd_choose_self h hj
    · simp [hp.ne_zero]
    · simp [Nat.choose_eq_zero_of_lt hj,hj.ne',show j ≠ 0 by omega]
  let E : ℤ[X] := (X+1)^p - (X^p+1)
  let B : ℤ[X] := X^p+1
  have he : (X+1 : ℤ[X])^(x*p) = (E+B)^x := by
    rw [mul_comm,pow_mul,show E+B=(X+1)^p from sub_add_cancel _ _]
  have hb (m : ℕ) : B^m = expand ℤ p ((X+1)^m) := by
    rw [map_pow,map_add,expand_X,map_one]
  rw [← coeff_X_add_one_pow (R:=ℤ),he,add_pow,Polynomial.finsetSum_coeff,sum_range_succ']
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
    hb x,coeff_expand_mul hp.pos,coeff_X_add_one_pow]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  by_cases h : i=0
  · rw [h,zero_add,pow_one,hb,coeff_mul_natCast]
    unfold E
    rw [frob_err_zero hp,zero_mul];exact dvd_zero _
  have hd : (p:ℤ[X])^(a+2) ∣ E^(i+1)*B^(x-(i+1))*(x.choose (i+1) : ℤ[X]) := by
    rw [mul_right_comm]
    apply dvd_mul_of_dvd_left
    apply dvd_trans _ (mul_dvd_mul_right (pow_dvd_pow_of_dvd hh (i+1)) _)
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul]
    exact
      map_dvd (Nat.castRingHom ℤ[X]) (choose_tail hp ho hx (by omega : 2 ≤ i+1))
  rw [← map_natCast (C : ℤ →+* ℤ[X]), ← map_pow, C_dvd_iff_dvd_coeff] at hd
  exact hd _
#print axioms choose_lift_strong
