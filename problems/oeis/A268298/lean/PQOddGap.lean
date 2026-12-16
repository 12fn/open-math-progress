import PQThird
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_odd_adj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (hp2 : p<q^2)
    (s x : ℕ) (hd : x ∣ q^(s+2)*(p*q^(s+1))) (hx : x<p*q^(s+1)) :
    x=q^(s+2) ∨ x≤p*q^s := by
  rw [show q^(s+2)*(p*q^(s+1))=p*q^(2*s+3) by ring] at hd
  obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hc
  have h0 := hq.pos
  rcases hp.eq_one_or_self_of_dvd b hb with rfl|rfl
  · rw [one_mul] at *
    rcases lt_trichotomy j (s+2) with h|h|h
    · right
      exact (Nat.pow_le_pow_right h0 (show j ≤ s+1 by omega)).trans
        (by rw [pow_succ'];gcongr)
    · exact .inl (by rw [h])
    exfalso
    exact (not_lt.mpr (calc
      p*q^(s+1) ≤ q^2*q^(s+1) := by gcongr
      _ ≤ q^j := by rw [← pow_add]; exact Nat.pow_le_pow_right h0 (by omega))) hx
  right
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right h0
  by_contra! h
  exact (not_lt.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h0 h))) hx

lemma pq_odd_shape {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (he : a (p*q^(2*s+3))=1) :
    p<8*q ∧ (q^2 ≤ 6*p ∨ 3*q<p) ∧ (640 ≤ q^(s+2) → p<6*q ∧
      (3*p+2 ≤ q^2 → 3*q<p → 107*q ≤ 20*p ∧ 5*p ≤ 28*q)) := by
  have h0 := hq.pos
  have h1 := pow_pos h0 s
  have h2 := pow_pos h0 (s+1)
  have hm : q^(s+2)*(p*q^(s+1))=p*q^(2*s+3) := by ring
  have ha := pq_odd_adj hp hq hqp hp2 s
  have hl : 3 ≤ q^(s+2) := le_trans (by omega : 3≤q) (Nat.le_self_pow (by omega) _)
  have huv : q^(s+2)<p*q^(s+1) := by rw [pow_succ'];gcongr
  have hz : p*q^s ≤ q^(s+2) := by rw [pow_add,mul_comm];gcongr
  obtain ⟨h8,h3,h6⟩ := pq_power_bounds hp hq hq5 hqp hl huv hz hm ha he
  have hb {m : ℕ} (h : p*q^(s+1)< m*q^(s+2)) : p< m*q := by
    rw [pow_succ' q (s+1),← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h (by omega)
  have hd (h : 3*q^(s+2)<p*q^(s+1)) : 3*q<p := by
    rw [pow_succ' q (s+1),← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h (by omega)
  refine ⟨hb h8,or_iff_not_imp_left.mpr (fun h => hd (h3 ?_)),fun hh => ⟨hb (h6 hh),?_⟩⟩
  · rw [← mul_assoc,show q^(s+2)=q^2*q^s by ring]
    gcongr;omega
  intro h hp3
  have ho : Odd (q^(s+2)*(p*q^(s+1))) := by
    rw [hm];exact (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)).pow
  have hn : ¬3 ∣ q^(s+2)*(p*q^(s+1)) := by rw [hm];exact pq_free hp hq hq5 hqp _
  have hg : 3*(p*q^s)+2 ≤ q^(s+2) := by
    rw [show q^(s+2)=q^2*q^s by ring]
    nlinarith [Nat.mul_le_mul_right (q^s) h]
  have hv : 3*q^(s+2)<p*q^(s+1) := by
    rw [pow_succ' q (s+1),← mul_assoc];gcongr
  obtain ⟨ha1,ha2⟩ := middle_third ho hn hh hv (by
    intro x hx hy;have := ha x hx hy;omega) (by rwa [hm])
  rw [pow_succ' q (s+1),← mul_assoc,← mul_assoc] at ha1 ha2
  exact ⟨le_of_mul_le_mul_right ha1 h2, le_of_mul_le_mul_right ha2 h2⟩
