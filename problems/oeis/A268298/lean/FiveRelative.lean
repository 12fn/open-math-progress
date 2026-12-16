import RelClasses
open Finset OMA.S_oeis_a268298
namespace A268298

lemma five_residue {t b j q m : ℕ} {Y Z : ℤ} (h5 : 5<q) (ht : t=3^(b+j)) (hb : 3<3^b)
    (hy : F (3^j*5-1) ((q-2)/3^b+1)=Y) (hz : F ((5*q+1)/3^b) (3^j*1+1) = -Z)
    (he : F (t*q) 5+F (t*5) q-F (5*q) t=0)
    (h1 : (3:ℤ)^m ∣ (q:ℤ)*(q-1)*(5*q+1))
    (h2 : (3:ℤ)^m ∣ Y*20*(5*q+1))
    (h3 : (3:ℤ)^m ∣ Z*4*(q-1)) :
    (3:ℤ)^(j+1+m) ∣ (q:ℤ)*(q-1)*(5*q+1)+Y*20*(5*q+1)+Z*4*(q-1) := by
  let W := 4*(q-1)*(5*q+1)
  have hx : frontBlock b j W 5 q = (q:ℤ)*(q-1)*(5*q+1) := by
    rw [frontBlock,if_neg (by decide : (5:ℕ)≠1),Nat.div_eq_of_lt (by omega : 5-2<3^b),
      show F (3^j*q-1) (0+1)=1 by simp [F],show W/(5-1)=(q-1)*(5*q+1) by
        dsimp [W];rw [mul_assoc];exact Nat.mul_div_cancel_left _ (by decide)]
    push_cast [Nat.cast_sub (by omega : 1≤q)]
    ring
  have hy' : frontBlock b j W q 5 = Y*20*(5*q+1) := by
    rw [frontBlock,if_neg (by omega : q≠1),hy,show W/(q-1)=4*(5*q+1) by
      dsimp [W];rw [mul_assoc,mul_left_comm];exact Nat.mul_div_cancel_left _ (by omega)]
    push_cast;ring
  have hz' : rearBlock b j W (5*q) 1 = -(Z*4*(q-1)) := by
    rw [rearBlock,if_neg (by omega : 5*q≠1),hz,show W/(5*q+1)=4*(q-1) from
      Nat.mul_div_cancel _ (by omega)]
    push_cast [Nat.cast_sub (by omega : 1≤q)]
    ring
  have ha := rel_front_block (W:=W) ht (by decide : 1<5) (by omega : 0<q)
    (dvd_mul_of_dvd_left (dvd_mul_right 4 _) _)
  have hb' := rel_front_block (W:=W) ht (by omega : 1<q) (by decide : 0<5)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hc := rel_rear_block (W:=W) ht (by omega : 1<5*q) (by decide : 0<1) (dvd_mul_left _ _)
  rw [hx] at ha
  rw [hy'] at hb'
  rw [hz',mul_one] at hc
  have hr := ((rel_mod_scale ht ha h1).add (rel_mod_scale ht hb' h2)).sub
    (rel_mod_scale ht hc (dvd_neg.mpr h3))
  rw [← add_mul,← sub_mul,he,zero_mul,← add_mul,← sub_mul,sub_neg_eq_add,
    Int.modEq_iff_dvd,sub_zero,mul_neg,dvd_neg,mul_comm _ (t:ℤ),
    mul_dvd_mul_iff_left (by rw [ht];positivity : (t:ℤ)≠0)] at hr
  exact hr
