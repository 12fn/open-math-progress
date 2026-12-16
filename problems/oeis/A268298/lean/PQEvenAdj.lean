import PQOddDone
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_even_adj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (hp2 : p<q^2)
    (s x : ℕ) (hd : x ∣ p*q^s*q^(s+2)) (hx : x<q^(s+2)) :
    x=p*q^s ∨ x≤q^(s+1) := by
  rw [show p*q^s*q^(s+2)=p*q^(2*s+2) by ring] at hd
  obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hc
  have h0 := hq.pos
  rcases hp.eq_one_or_self_of_dvd b hb with rfl|rfl
  · rw [one_mul] at *
    right
    apply Nat.pow_le_pow_right h0
    by_contra! h
    exact hx.not_ge (Nat.pow_le_pow_right h0 h)
  rcases lt_trichotomy j s with h|h|h
  · right
    exact (Nat.mul_le_mul_right _ hp2.le).trans
      (by rw [← pow_add];exact Nat.pow_le_pow_right h0 (by omega))
  · exact .inl (by rw [h])
  exfalso
  exact hx.not_ge (calc
    q^(s+2) = q*q^(s+1) := pow_succ' _ _
    _ ≤ b*q^j := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right h0 h))

lemma pq_even_shape {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (he : a (p*q^(2*s+2))=1) :
    q^2<8*p ∧ ((q<18 ∧ p<6*q) ∨ (18≤q ∧ 3*p+1<q^2)) := by
  have h0 := hq.pos
  have h1 := pow_pos h0 s
  have hm : p*q^s*q^(s+2)=p*q^(2*s+2) := by ring
  have hu : 3 ≤ p*q^s := le_trans (by omega : 3 ≤ p) (Nat.le_mul_of_pos_right _ h1)
  have huv : p*q^s < q^(s+2) := by rw [pow_add,mul_comm p];gcongr
  have hz : q^(s+1) ≤ p*q^s := by rw [pow_succ'];gcongr
  obtain ⟨h8,h3,_⟩ := pq_power_bounds hp hq hq5 hqp hu huv hz hm (pq_even_adj hp hq hqp hp2 s) he
  rw [show q^(s+2)=q^2*q^s by ring,← mul_assoc] at h8
  refine ⟨lt_of_mul_lt_mul_right h8 (by omega),?_⟩
  by_cases hh : p<6*q
  · by_cases hq' : q<18
    · exact .inl ⟨hq',hh⟩
    right
    exact ⟨by omega,by nlinarith⟩
  have ht := h3 (by rw [pow_succ',← mul_assoc];gcongr;omega)
  rw [show q^(s+2)=q^2*q^s by ring,← mul_assoc] at ht
  have hlt := lt_of_mul_lt_mul_right ht (by omega)
  have hq' : 18 ≤ q := by by_contra! h; nlinarith
  exact .inr ⟨hq',odd_step ((by decide : Odd 3).mul (hp.odd_of_ne_two (by omega)))
    (hq.odd_of_ne_two (by omega)).pow hlt⟩
