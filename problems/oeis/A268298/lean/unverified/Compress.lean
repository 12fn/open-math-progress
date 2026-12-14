import Lift
open Finset OMA.S_oeis_a268298
namespace A268298

lemma F_unshift_scale {p a x : ℕ} (hp : p.Prime) (ho : Odd p) (hx : p^a ∣ x) (y : ℕ) :
    F (x*p) (y*p+1) ≡ F x (y+1) [ZMOD (p:ℤ)^(a+2)] := by
  rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,mul_comm y p,pow_mul,ho.neg_one_pow,mul_comm p y]
  exact (choose_lift_strong hp ho hx y).mul_left _

lemma F_shift_id {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    F (x-1) y * (x:ℤ) = -(↑y * F x (y+1)) := by
  simpa only [Nat.sub_add_cancel hx] using F_mul_upper (d := x-1) hy

lemma F_shift_scale {p a y x : ℕ} (hp : p.Prime) (ho : Odd p)
    (hy : p^a ∣ y) (hy0 : 0 < y) (hx : 0 < x) :
    F (x*p-1) (y*p) ≡ F (x-1) y [ZMOD (p:ℤ)^(a+2)] := by
  have hp0 := hp.pos
  obtain ⟨b,w,hw,hxw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' p hp.one_lt.ne'
  have hs := F_unshift_scale hp ho (show p^b ∣ x from ⟨w,hxw⟩) y
  have he : F (x*p-1) (y*p) * (x:ℤ) = -(↑y * F (x*p) (y*p+1)) := by
    have hh := F_shift_id (Nat.mul_pos hx hp0) (Nat.mul_pos hy0 hp0)
    rw [Nat.cast_mul,Nat.cast_mul,mul_right_comm (y:ℤ),← mul_assoc,← neg_mul] at hh
    exact mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) hh
  have hd := mul_dvd_mul (show (p:ℤ)^a ∣ (y:ℤ) by exact_mod_cast hy) hs.dvd
  rw [← pow_add,show a+(b+2)=a+2+b by omega,pow_add] at hd
  rw [Int.modEq_iff_dvd]
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right (a+2)
    (b := (w:ℤ)) (by exact_mod_cast hw)
  apply (mul_dvd_mul_iff_right (by positivity : (p:ℤ)^b ≠ 0)).mp
  rw [mul_assoc,mul_comm (w:ℤ), show (p:ℤ)^b*w=(x:ℤ) by exact_mod_cast hxw.symm,sub_mul,he,
      F_shift_id hx hy0]
  convert! dvd_neg.mpr hd using 1
  ring

lemma lucas_minus_power {p u : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : 0 < u) (n r : ℕ) :
    F (u*p^r-1) (n+1) ≡ F (u-1) (n/p^r+1) [ZMOD (p:ℤ)] := by
  have hp0 := hp.pos
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc]
    refine (lucas_minus_one hp ho (by positivity : 0 < u*p^r) n).trans ?_
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^r)] using ih (n/p)

lemma lucas_plus_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (u v r : ℕ) :
    F v (u*p^r+1) ≡ F (v/p^r) (u+1) [ZMOD (p:ℤ)] := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc]
    refine (lucas_plus_one hp ho _ _).trans ?_
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^r)] using ih (v/p)
#print axioms F_shift_scale
#print axioms lucas_minus_power

lemma cancel_many {p d r : ℕ} {x c c₀ : ℤ} (hp : p.Prime) (hd : ¬p ∣ d)
    (h : x*d=(p:ℤ)^r*c) (hc : c ≡ c₀ [ZMOD (p:ℤ)]) :
    x ≡ (p:ℤ)^r*(c₀*inverseRepr p d) [ZMOD (p:ℤ)^(r+1)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  have hx : (p:ℤ)^r ∣ x := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right r
    (b := (d:ℤ)) (by exact_mod_cast hd) (by rw [h];exact dvd_mul_right _ _)
  obtain ⟨z,rfl⟩ := hx
  rw [mul_assoc] at h
  have he := mul_left_cancel₀ (by positivity : (p:ℤ)^r ≠ 0) h
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff,inverseRepr,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← ZMod.intCast_eq_intCast_iff,← he,Int.cast_mul,Int.cast_natCast] at hc
  have hdn : (d : ZMod p) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  rw [← hc,mul_assoc,mul_inv_cancel₀ hdn,mul_one]
