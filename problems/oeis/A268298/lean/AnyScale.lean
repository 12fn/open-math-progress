import AnyPair
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pair_nine_scale {p q k t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hpq : p≠q)
    (ht : t=3^(k+1)) (hl : 2*(p*q)<3*t) (hm : t+1<p*q)
    (hu : 0 < u) (ha : u ∣ p-1) (hbc : u ∣ q-1 ∨ u ∣ p*q+1)
    (he : a (3^k*(p*q))=1) :
    9*u ∣ (p*(p-1)+q*(q-1))*(p*q+1)+(p-1)*(q-1)*(p*q+1).choose t := by
  have h5 := Nat.mul_le_mul_right q hp5
  have h0 : 0 < t := by omega
  have hq3 : q ≤ 3^k := by rw [pow_succ'] at ht;omega
  let W := (p-1)*(q-1)*(p*q+1)/u
  have hw : u*W=(p-1)*(q-1)*(p*q+1) := Nat.mul_div_cancel'
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _)
  have aux (d n : ℕ) (hd : 0 < d) (hn : u ∣ n) (heq : u*W=d*n) :
      d ∣ W ∧ u*(W/d)=n := by
    have h1 : W=d*(n/u) := by
      apply Nat.mul_left_cancel hu
      rw [heq,mul_left_comm u,Nat.mul_div_cancel' hn]
    rw [h1,Nat.mul_div_cancel_left _ hd,Nat.mul_div_cancel' hn]
    exact ⟨dvd_mul_right _ _,rfl⟩
  obtain ⟨h1,h1'⟩ := aux (p-1) ((q-1)*(p*q+1)) (by omega)
    (by rcases hbc with h|h;exact dvd_mul_of_dvd_left h _;exact dvd_mul_of_dvd_right h _)
    (by rw [hw,mul_assoc])
  obtain ⟨h2,h2'⟩ := aux (q-1) ((p-1)*(p*q+1)) (by omega)
    (dvd_mul_of_dvd_left ha _) (by rw [hw];ring)
  obtain ⟨h3,h3'⟩ := aux (p*q+1) ((p-1)*(q-1)) (by omega)
    (dvd_mul_of_dvd_left ha _) (by rw [hw,mul_comm])
  have h : 3^(1+1) ∣ q*(W/(p-1))+p*(W/(q-1))+(W/(p*q+1))*(p*q+1).choose t := by
    rcases lt_or_gt_of_ne hpq with h|h
    · exact upper_pair_weight hp hq hp5 h ht ht (by omega) hq3 hm h3 h1 h2 he
    have hp3 : p ≤ 3^k := by have hh := Nat.mul_le_mul_left p hq5;rw [pow_succ'] at ht;omega
    rw [mul_comm p q] at hm he h3 ⊢
    rw [add_comm (q*_)]
    exact upper_pair_weight hq hp hq5 h ht ht (by omega) hp3 hm h3 h2 h1 he
  have h' := mul_dvd_mul_left u h
  rw [mul_add,mul_add,mul_left_comm u q,h1',mul_left_comm u p,h2',← mul_assoc u,h3',
    mul_comm u] at h'
  rwa [add_mul,mul_assoc p,mul_assoc q,add_comm (p*_)]
