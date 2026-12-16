import TvSign
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tv_monic (t w : ℤ) (ht : 9≤t) (H : ℕ) (hh : 0<H) :
    (w-t^2*H)*(w+(t^2-t)*H)*(w-H)+t*(w-t*H)*(t-1)*H^2≠0 := by
  induction H using Nat.strong_induction_on generalizing w with
  | h H ih =>
    by_cases hn : H=1
    · subst H
      simpa only [Nat.cast_one,mul_one,one_pow,show w+(t^2-t)=w+t^2-t by ring] using tv_sign (w:=w) ht
    let d := H.minFac
    have hd : d.Prime := Nat.minFac_prime hn
    obtain ⟨y,hy⟩ := Nat.minFac_dvd H
    change H=d*y at hy
    have hy0 : 0<y := Nat.pos_of_mul_pos_left (hy ▸ hh : 0<d*y)
    have hyH : y<H := by rw [hy];exact lt_mul_of_one_lt_left hy0 hd.one_lt
    intro he
    rw [hy,Nat.cast_mul] at he
    have hw : (d:ℤ)∣w^3 := by
      refine ⟨(y:ℤ)*(t^2*w^2-(w-t^2*(d*y))*((t^2-t)*w-(w+(t^2-t)*(d*y)))-
          t*(w-t*(d*y))*(t-1)*(d*y)),?_⟩
      linarith only [he]
    obtain ⟨j,hj⟩ := (Nat.prime_iff_prime_int.mp hd).dvd_of_dvd_pow hw
    rw [hj] at he
    apply ih y hyH j hy0
    apply (mul_eq_zero.mp (show (d:ℤ)^3*((j-t^2*y)*(j+(t^2-t)*y)*(j-y)+t*(j-t*y)*(t-1)*y^2)=0 by
      linarith only [he])).resolve_left (by have := hd.pos;positivity)

def tvF (t z H : ℤ) := (z-t*H)*(z+t*H-H)*(t*z-H)+(z-H)*(t-1)*H^2

lemma tv_nonzero {t z : ℤ} {H : ℕ} (ht : 9≤t) (hh : 0<H) : tvF t z H≠0 := by
  intro he
  unfold tvF at he
  apply tv_monic t (t*z) ht H hh
  linarith only [congrArg (fun v : ℤ => t^2*v) he]

lemma tv_div {t p q H J : ℤ} (hd : q ∣ (p-t)*(p+t-1)*(t*p-1)+(p-1)*(t-1)) :
    q ∣ tvF t (H*p-J*q) H := by
  obtain ⟨a,ha⟩ := hd
  unfold tvF
  refine ⟨H^3*a-J*((H*p-J*q+t*H-H)*(t*(H*p-J*q)-H)+
    (H*p-t*H)*(t*(H*p-J*q)-H)+(H*p-t*H)*(H*p+t*H-H)*t+(t-1)*H^2),?_⟩
  linarith only [congrArg (fun v : ℤ => H^3*v) ha]
