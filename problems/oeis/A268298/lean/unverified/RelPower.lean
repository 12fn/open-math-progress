import RelShift
open Finset OMA.S_oeis_a268298
namespace A268298

theorem rel_down_pow {u p j : ℕ} (hp : p.Prime) (hu : 0<u) (hd : p^j ∣ u) (n b : ℕ) :
    RelUnit p (j+1) (F (u*p^b-1) (n+1)) (F (u-1) (n/p^b+1)) := by
  have hp0 := hp.pos
  induction b generalizing n with
  | zero => simp;exact .refl hp _
  | succ b ih =>
    rw [pow_succ,← mul_assoc]
    apply (rel_down_step hp (by positivity) (dvd_mul_of_dvd_left hd _) n).trans hp
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^b)] using ih (n/p)

theorem rel_up_pow {u p j : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p^j ∣ u) (n b : ℕ) :
    RelUnit p (j+1) (F n (u*p^b+1)) (F (n/p^b) (u+1)) := by
  induction b generalizing n with
  | zero => simp;exact .refl hp _
  | succ b ih =>
    rw [pow_succ,← mul_assoc]
    apply (rel_up_step hp ho (dvd_mul_of_dvd_left hd _) n).trans hp
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^b)] using ih (n/p)

lemma rel_front {u p j e : ℕ} (hp : p.Prime) (hu : 0<u) (hd : p^j ∣ u) (he : 1<e) (b : ℕ) :
    RelUnit p (j+1) (F (u*p^b) e * ((e:ℤ)-1))
      (F (u-1) ((e-2)/p^b+1)*(-↑(u*p^b:ℕ))) := by
  have hp0 := hp.pos
  have h := F_mul (by positivity : 0 < u*p^b) he
  rw [Nat.cast_sub (by omega : 1≤e),Nat.cast_one] at h
  rw [h,← neg_mul,mul_comm]
  simpa only [F,Nat.add_sub_cancel] using (rel_down_pow hp hu hd (e-2) b).scale (-↑(u*p^b:ℕ))

lemma rel_rear {u p j : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0<u) (hd : p^j ∣ u) (e b : ℕ) :
    RelUnit p (j+1) (F e (u*p^b) * ((e:ℤ)+1))
      (F ((e+1)/p^b) (u+1)*(-↑(u*p^b:ℕ))) := by
  have hp0 := hp.pos
  have h := F_mul_upper (d:=e) (by positivity : 0 < u*p^b)
  rw [Nat.cast_add,Nat.cast_one] at h
  rw [h,← neg_mul,mul_comm]
  exact (rel_up_pow hp ho hd (e+1) b).scale _
