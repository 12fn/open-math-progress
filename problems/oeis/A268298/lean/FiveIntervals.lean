import FiveWJoin
open Finset OMA.S_oeis_a268298
namespace A268298

lemma five_exp {u l c x : ℕ} (hx : 2000 ≤ x)
    (h0 : (c*2000)^2*u^2000 < l^2000) (h1 : 2001^2*u ≤ 2000^2*l) :
    (c*x)^2*u^x < l^x := by
  induction x,hx using Nat.le_induction with
  | base => exact h0
  | succ x hx ih =>
    have hl : 0<l := Nat.pos_of_ne_zero fun h => by
      rw [h,zero_pow (by omega : x≠0)] at ih;exact Nat.not_lt_zero _ ih
    have h : (x+1)^2*u ≤ x^2*l := by
      apply (Nat.mul_le_mul_left_iff (by decide : 0<2000^2)).mp
      have ht := Nat.pow_le_pow_left (show 2000*(x+1)≤2001*x by omega) 2
      rw [mul_pow,mul_pow] at ht
      calc
        _ = 2000^2*(x+1)^2*u := by ring
        _ ≤ 2001^2*x^2*u := Nat.mul_le_mul_right _ ht
        _ = x^2*(2001^2*u) := by ring
        _ ≤ x^2*(2000^2*l) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    rw [pow_succ u,pow_succ l]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih hl)
    convert! Nat.mul_le_mul_left (c^2*u^x) h using 1 <;> ring

lemma five_range {x y d a b e f L U : ℕ} (hx : 2000 ≤ x) (hxy : x<y) (hu : 5*y ≤ 12*x)
    (hd : 0<d) (ha : 0<a) (hb : 0<b) (he : 0<e) (hf : 0<f)
    (hab : a+b=5*d) (hl : a*x<y*d) (hr : 5*y*e ≤ (e+f)*x)
    (hw : L^d*(a^a*b^b)^2 ≤ ((a+b)^(a+b))^2)
    (hw' : ((e+f)^(e+f))^2 ≤ U^e*(e^e*f^f)^2)
    (h0 : (50*d*2000)^2*U^2000 < L^2000) (h1 : 2001^2*U ≤ 2000^2*L) :
    2*fiveA x y < fiveA y x := by
  have h2 := five_lower hx hd ha hb hab hl hu hw
  have h3 := five_upper he he hf (mul_comm x e) (by omega : x ≤ 5*y) hr hw'
  have hv : (fiveA x y)^2 ≤ U^x := by
    have h4 := choose_prev_upper (c:=1) (by omega : 0<x) (by omega : x≤5*y) (by omega)
    rw [one_mul] at h4
    exact (Nat.pow_le_pow_left h4 _).trans h3
  have hh := five_exp hx h0 h1
  apply (Nat.mul_lt_mul_left (by positivity : 0<(a+b)*(5*x))).mp
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  refine lt_of_le_of_lt ?_ (hh.trans_le h2)
  rw [hab]
  convert! Nat.mul_le_mul_left ((50*d*x)^2) hv using 1
  ring
