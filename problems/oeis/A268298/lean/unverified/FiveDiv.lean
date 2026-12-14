import GroupOdd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fifth_div_size {p t b : ℕ} (hp : 256 ≤ p)
    (ht : t+2*p^2+p*b=p^3+b) (hl : 2*p^3<2*t+5*p^2) :
    let U := p^2+2*p+b+4
    U ≤ (p^5+1)/t ∧ (p^5+1)/t < U+2 := by
  dsimp only
  have hp3 : 256*p^2 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
  have ht0 : 0 < t := by nlinarith
  have hb : 15*b ≤ 8*p := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left (p-1) hh,show p-1+1=p by omega,
      congrArg (fun x => x*b) (show p-1+1=p by omega : p-1+1=p),
      congrArg (fun x => x*p) (show p-1+1=p by omega : p-1+1=p)]
  have he : p^5+1+b^2+4*b =
      (p^2+2*p+b+4)*t+(3*b+8)*p^2+(b^2+2*b)*p+1 := by
    nlinarith only [congrArg (fun x => (p^2+2*p+b+4)*x) ht]
  have h1 : 3*(3*b+8) ≤ 5*p := by omega
  have h2 : 10*(b^2+2*b) ≤ 3*p^2 := by nlinarith [Nat.pow_le_pow_left hb 2]
  rw [Nat.le_div_iff_mul_le ht0,Nat.div_lt_iff_lt_mul ht0]
  constructor
  · nlinarith [Nat.mul_le_mul_right (p^2) (by omega : 8 ≤ 3*b+8)]
  nlinarith only [Nat.mul_le_mul_right (p^2) h1, Nat.mul_le_mul_right p h2,
    he,hl,hp3,show 256^2 ≤ p^2 from Nat.pow_le_pow_left hp _,Nat.zero_le (b^2),Nat.zero_le b]

lemma fifth_quotient {p t : ℕ} (hp : 256 ≤ p) (hc : p ≡ 2 [MOD 3]) (ht : 3 ∣ t)
    (hu : t+2*p^2<p^3) (hl : 2*p^3<2*t+5*p^2) (hd : p ∣ t+t/p) :
    ¬ (p^5+1)/t ≡ 2 [MOD 3] := by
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
  have hh := fifth_div_size hp h6 hl
  dsimp only at hh
  have ht3 : t ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr ht
  have h7 := ((ht3.add ((hc.pow 2).mul_left 2)).add (hc.mul_right (t%p)))
  rw [h6] at h7
  have h8 := h7.symm.trans ((hc.pow 3).add_right (t%p))
  have h9 : t%p ≡ 0 [MOD 3] := by unfold Nat.ModEq at *;omega
  have h10 := (((hc.pow 2).add (hc.mul_left 2)).add h9).add_right 4
  unfold Nat.ModEq at *
  omega
#print axioms fifth_quotient
