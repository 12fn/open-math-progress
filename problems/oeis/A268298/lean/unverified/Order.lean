import EvenBound
open Finset OMA.S_oeis_a268298
namespace A268298

lemma near_square_odd {p l s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 0 < l) (ht : 3^l < p^(2*s)) (hd : p^s ∣ 3^l-1) : Odd l := by
  rcases Nat.even_or_odd l with ⟨m,hm⟩|ho
  · have hmo : Odd (3^m) := (by decide : Odd 3).pow
    have hpo : Odd (p^s) := (hp.odd_of_ne_two (by omega)).pow
    have hm1 : 1 < 3^m := one_lt_pow₀ (by decide) (by omega)
    rw [hm,pow_add,mul_comm 2,pow_mul] at ht
    have hlt : 3^m < p^s := by rw [sq] at ht;exact lt_of_not_ge fun h => ht.not_ge (Nat.mul_le_mul h h)
    obtain ⟨v,hv⟩ := hmo
    obtain ⟨w,hw⟩ := hpo
    have hprod : p^s ∣ (3^m-1)*(3^m+1) := by
      rw [hm,pow_add] at hd
      rwa [show (3^m-1)*(3^m+1)=3^m*3^m-1 by
        rw [Nat.sub_mul,one_mul,mul_add,mul_one];omega]
    by_cases h : p ∣ 3^m-1
    · have hn : ¬p ∣ 3^m+1 := by
        intro h'
        have hh := Nat.dvd_sub h' h
        rw [show 3^m+1-(3^m-1)=2 by omega] at hh
        have := Nat.le_of_dvd (by decide : 0 < 2) hh
        omega
      have := Nat.le_of_dvd (by omega : 0 < 3^m-1) (hp.prime.pow_dvd_of_dvd_mul_right s hn hprod)
      omega
    have := Nat.le_of_dvd (by omega : 0 < 3^m+1) (hp.prime.pow_dvd_of_dvd_mul_left s h hprod)
    omega
  exact ho

lemma divisor_square_growth {x d : ℕ} (hx : 9 ≤ x) (hd : 3 ≤ d) :
    ((x-1)*d)^2 < x^d := by
  have hh : d^2 ≤ x^(d-2) := by
    induction d,hd using Nat.le_induction with
    | base => simpa only [show 3-2=1 by decide,pow_one,show (3:ℕ)^2=9 by decide] using hx
    | succ d hd ih =>
      rw [show d+1-2=d-2+1 by omega,pow_succ]
      exact le_trans (by nlinarith : (d+1)^2 ≤ d^2*9) (Nat.mul_le_mul ih hx)
  rw [mul_pow]
  calc
    _ < x^2*d^2 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by decide)) (by positivity)
    _ ≤ x^2*x^(d-2) := Nat.mul_le_mul_left _ hh
    _ = x^d := by rw [← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ d)]
#print axioms near_square_odd

lemma three_order_near {p l s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 0 < l) (hs : 0 < s) (ht : 3^l < p^(2*s)) (hd : p^s ∣ 3^l-1) :
    orderOf (3 : ZMod p) = l := by
  let e := orderOf (3 : ZMod p)
  have : Fact p.Prime := ⟨hp⟩
  have h3 : ¬p ∣ 3 := fun h => (by have := Nat.le_of_dvd (by decide : 0 < 3) h;omega)
  have hh := near_square_odd hp hp5 hl ht hd
  have hdiv : e ∣ l := by
    have hh' := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ 3^l)).mpr
      ((dvd_pow_self p hs.ne').trans hd)
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh'.symm
  have he0 := Nat.pos_of_dvd_of_pos hdiv hl
  have he1 : 1 < 3^e := one_lt_pow₀ (by decide) he0.ne'
  have he : p ∣ 3^e-1 := by
    apply (Nat.modEq_iff_dvd' he1.le).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact (pow_orderOf_eq_one (3:ZMod p)).symm
  have he2 : 2 ≤ e := by
    by_contra! h
    rw [show e=1 by omega,pow_one] at he
    have := Nat.le_of_dvd (by decide : 0 < 3-1) he
    omega
  obtain ⟨d,hed⟩ := hdiv
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hed;omega)
  by_cases hd1 : d=1
  · rw [hd1,mul_one] at hed;exact hed.symm
  have hd3 : 3 ≤ d := by
    obtain ⟨m,hm⟩ := hh
    by_contra! h
    rw [show d=2 by omega] at hed
    omega
  have hpow := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) he1 he
    (fun h => h3 (hp.dvd_of_dvd_pow h)) hd0.ne'
  rw [one_pow,← pow_mul,← hed] at hpow
  have h1 := (padicValNat_dvd_iff_le (by have := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hl.ne';omega :
    3^l-1 ≠ 0)).mp hd
  rw [hpow,← padicValNat.mul (by omega : 3^e-1 ≠ 0) hd0.ne'] at h1
  have hepos : 0 < 3^e-1 := by omega
  have h2 := (padicValNat_dvd_iff_le (by positivity : (3^e-1)*d ≠ 0)).mpr h1
  have hle := Nat.le_of_dvd (by positivity : 0 < (3^e-1)*d) h2
  have hlt := divisor_square_growth (Nat.pow_le_pow_right (by decide : 0 < 3) he2) hd3
  rw [← pow_mul,← hed] at hlt
  rw [mul_comm 2,pow_mul] at ht
  exact (hlt.not_ge (ht.le.trans (Nat.pow_le_pow_left hle 2))).elim
#print axioms three_order_near

theorem even_order {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (ha : a (3^k*p^(2*s))=1) :
    Odd (k+1) ∧ orderOf (3 : ZMod p) = k+1 ∧ k+1 ∣ p-1 ∧ p^s ∣ 3^(p-1)-1 := by
  have hp2 : p ≠ 2 := by
    intro h;subst p;exact cofactor_power_two k (2*s-1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)])
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
    omega
  obtain ⟨v,hv,hv0,hvp,_⟩ := pure_even_obstruction hp hp3 hp2 hs ha
  have ht : 3^(k+1) < p^(2*s) := by
    rw [show 2*s=2*s-2+2 by omega] at ha ⊢
    exact (inner_endpoint hp hp3 hp2 ha).1
  have hd : p^s ∣ 3^(k+1)-1 := ⟨v,by omega⟩
  have ho := three_order_near hp hp5 (by omega) hs ht hd
  have h3 : ¬p ∣ 3 := fun h => (by have := Nat.le_of_dvd (by decide : 0 < 3) h;omega)
  have h3' : (3:ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 p).mp h3)
  have : Fact p.Prime := ⟨hp⟩
  have hl := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h3')
  rw [ho] at hl
  refine ⟨near_square_odd hp hp5 (by omega) ht hd,ho,hl,?_⟩
  obtain ⟨z,hz⟩ := hl
  have hm := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 3))).mpr hd
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 3))).mp
  rw [hz,pow_mul]
  simpa only [one_pow] using hm.pow z
#print axioms even_order
