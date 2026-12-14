import OddPartial
open Finset OMA.S_oeis_a268298
namespace A268298

lemma cube_digit_data {p t : ℕ} (hp : 256 ≤ p) (hc : p ≡ 2 [MOD 3]) (ht : 3 ∣ t)
    (hu : t+2*p^2<p^3) (hl : 2*p^3<2*t+5*p^2) (hd : p ∣ t+t/p) :
    t+2*p^2+p*(t%p)=p^3+t%p ∧ 3 ∣ t%p ∧ t/p+t%p=p*(p-2) := by
  obtain ⟨j,hj,hj',hj''⟩ := digit_multiple (by omega : 0 < p) hd
  have h3 : p < j+3 := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h4 : j+1 < p := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h5 : p=j+2 := by omega
  have h6 : t+2*p^2+p*(t%p)=p^3+t%p := by
    have h7 := congrArg (fun x => x*(t%p)) (show p-1+1=p by omega)
    nlinarith [congrArg (fun x => p^2*x) h5]
  refine ⟨h6,?_,?_⟩
  · have ht3 : t ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr ht
    have h7 := ((ht3.add ((hc.pow 2).mul_left 2)).add (hc.mul_right (t%p)))
    rw [h6] at h7
    have h8 := h7.symm.trans ((hc.pow 3).add_right (t%p))
    unfold Nat.ModEq at h8;omega
  apply Nat.mul_left_cancel (by omega : 0 < p)
  rw [show p-2=j by omega]
  nlinarith [Nat.mod_add_div t p,congrArg (fun x => p^2*x) h5]

theorem odd_cube_harm {p s k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hs : 2 ≤ s)
    (hl : 2*p^3 < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^3)
    (he : a (3^k*p^(2*s+1))=1) :
    let z := 3^(k+1)%p
    3 ∣ z ∧ (p:ℤ) ∣ (z:ℤ)*partialH p z+3 := by
  let t := 3^(k+1)
  obtain ⟨_,h1,h2,hc,_,_,hd⟩ := odd_near_three hp hp' hs hl hu he
  obtain ⟨h3,h4,h5⟩ := cube_digit_data hp' hc (dvd_pow_self _ (by omega : k+1 ≠ 0)) h1 h2 hd
  have hn : ¬p ∣ 3^(k+1)-1 := by
    intro h
    have h0 : 0 < t := by unfold t;positivity
    have h7 : t%p=1 := by
      have hh := (Nat.modEq_iff_dvd' h0).mpr h
      simpa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] using hh.symm
    change 3 ∣ t%p at h4
    omega
  have h6 := odd_second hp (by omega) (by omega) hs
    (fun h => hn ((dvd_pow_self _ (by omega : s-1 ≠ 0)).trans h)) he
  have h7 := coeff_partial_harm hp h6 h5
  rw [Nat.div_eq_of_lt (by omega : 3^(k+1)<p^3),if_pos (by omega : 3^(k+1) ≤ p^3),
    Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat,Nat.cast_zero] at h7
  refine ⟨h4,?_⟩
  convert! dvd_sub (dvd_refl (p:ℤ)) h7 using 1
  ring
#print axioms odd_cube_harm
