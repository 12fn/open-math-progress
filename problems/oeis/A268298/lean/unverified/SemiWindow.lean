import Cross
open Finset OMA.S_oeis_a268298
namespace A268298

theorem large_odd_prime {k L q : ℕ} (hq : q.Prime) (ho : Odd (L*q))
    (h3 : ¬3 ∣ L*q) (hk : 1 ≤ k) (hu : 3*(3^(k+1)*L) ≤ 2*q) :
    a (3^k*(L*q)) ≠ 1 := by
  let t := 3^(k+1)
  have ht : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  change 3*(t*L) ≤ 2*q at hu
  have hL := (Nat.odd_mul.mp ho).1.pos
  have hd : 3 ≤ t*L := by nlinarith
  have hlt : t*L < q := by omega
  intro he
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he hq.one_lt hL (mul_comm _ _)
    (min_eq_left hlt.le) (by change t*(L*q)=t*L*q;ring) hd hu
  have h1 : x < t*y := by
    rcases cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx hq.one_lt hxy (mul_comm q L) hn with h|h
    · exact h.1
    · exact (not_lt_of_ge hlt.le h.1).elim
  have hqxy : q ∣ x*y := hxy.symm ▸ dvd_mul_left q L
  have h2 : x ≤ L := by
    rcases hq.dvd_or_dvd hqxy with hd|hd
    · have hqx := Nat.le_of_dvd (by omega : 0 < x) hd
      have hyL : y ≤ L := (Nat.mul_le_mul_left_iff hq.pos).mp
        ((Nat.mul_le_mul_right _ hqx).trans_eq (hxy.trans (mul_comm _ _)))
      have := Nat.mul_le_mul_left t hyL
      omega
    · have hqy := Nat.le_of_dvd hy hd
      exact (Nat.mul_le_mul_right_iff hq.pos).mp ((Nat.mul_le_mul_left _ hqy).trans_eq hxy)
  have h3' := hb.trans_le (min_le_right _ _)
  have h4 := cutoff_bound (l := q) hd
  have h5 := Nat.mul_le_mul_right L ht
  change cutoff (t*L) q < x at h3'
  omega

lemma two_prime_min {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p*q).minFac = p := by
  have h1 := Nat.minFac_le_of_dvd hp.one_lt (dvd_mul_right p q)
  have h2 := Nat.minFac_prime (show p*q ≠ 1 by have := hp.one_lt; nlinarith)
  rcases h2.dvd_or_dvd (Nat.minFac_dvd _) with hd|hd
  · exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left h2.ne_one
  · have hh := (hq.eq_one_or_self_of_dvd _ hd).resolve_left h2.ne_one
    omega

theorem semiprime_window {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp20 : 20 ≤ p) (hpq : p < q) (he : a (3^k*(p*q)) = 1) :
    1 ≤ k ∧ ((2*(p*q) < 3*3^(k+1) ∧ 3^(k+1) < p*q) ∨
      (2*3^(k+1)*p < 3*q ∧ 2*q < 3*(3^(k+1)*p))) := by
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero,one_mul] at he
    exact semiprime hp hq (by omega) (by omega) hpq he
  have hm := two_prime_min hp hq hpq
  have hd := (show 20 ≤ (p*q).minFac by omega)
  have h3 : ¬3 ∣ p*q := fun h =>
    (by have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h;omega)
  refine ⟨hk,?_⟩
  rcases rough_window (by nlinarith) h3 hd he with h|h
  · exact Or.inl h
  right
  rw [hm] at h
  constructor
  · exact (Nat.mul_lt_mul_left hp.pos).mp (by nlinarith)
  · exact lt_of_not_ge (fun hu => large_odd_prime hq (odd_of_large_minFac hd) h3 hk hu he)
#print axioms semiprime_window
