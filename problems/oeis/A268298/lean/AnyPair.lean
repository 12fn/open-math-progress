import AnySum
open Finset OMA.S_oeis_a268298
namespace A268298

lemma upper_pair_weight {p q k t b j W : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p<q)
    (ht : t=3^(k+1)) (hb : t=3^(b+j)) (hs : q<t) (hs' : q ≤ 3^b)
    (hm : t+1<p*q) (hd : p*q+1 ∣ W) (hpw : p-1 ∣ W) (hqw : q-1 ∣ W)
    (he : a (3^k*(p*q))=1) :
    3^(j+1) ∣ q*(W/(p-1))+p*(W/(q-1))+(W/(p*q+1))*(p*q+1).choose t := by
  have h := semi_variable (k:=k) hp hq (by omega) (by omega) hpq
  rw [he,sub_self,← ht] at h
  have ht0 : 1 < t := by omega
  have h1 := any_front hp.one_lt hq.one_lt hb (by omega) hpw (.inl (hpq.le.trans hs'))
  have h2 := any_front hq.one_lt hp.one_lt hb hs hqw (.inl hs')
  have h3 := any_rear (show Odd t by rw [ht];exact (by decide : Odd 3).pow) ht0 hm hd
  have h4 := (h1.add h2).add (show G t (p*q)*W ≡ -((t:ℤ)*↑((W/(p*q+1))*(p*q+1).choose t:ℕ)) [ZMOD (t:ℤ)*3^(j+1)] by rw [h3])
  rw [← add_mul,← add_mul,← h,zero_mul] at h4
  apply any_cancel (by omega : 0 < t)
  rw [Nat.cast_add,Nat.cast_add,mul_add,mul_add,neg_add,neg_add]
  exact h4

lemma upper_pair_weight_product {p q k t b j : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p<q)
    (ht : t=3^(k+1)) (hb : t=3^(b+j)) (hs : q<t) (hs' : q ≤ 3^b)
    (hm : t+1<p*q) (he : a (3^k*(p*q))=1) :
    3^(j+1) ∣ (p*(p-1)+q*(q-1))*(p*q+1)+(p-1)*(q-1)*(p*q+1).choose t := by
  let W := (p-1)*(q-1)*(p*q+1)
  have h := upper_pair_weight (W:=W) hp hq hp5 hpq ht hb hs hs' hm (dvd_mul_left _ _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) he
  dsimp only [W] at h
  rw [Nat.mul_div_cancel _ (Nat.succ_pos _),mul_assoc (p-1),Nat.mul_div_cancel_left _ (by omega : 0<p-1),
    mul_left_comm (p-1),Nat.mul_div_cancel_left _ (by omega : 0<q-1)] at h
  rwa [add_mul,mul_assoc p,mul_assoc q,add_comm (p*_)]
