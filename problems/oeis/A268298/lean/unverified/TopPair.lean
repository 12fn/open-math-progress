import BigFront
open Finset OMA.S_oeis_a268298
namespace A268298

lemma strict_top_gap {p r k : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 2 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    2187*(p^r+1-3^(k+1)) < 3^(k+1) := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rw [hmin];omega) hl he).2
  have hr' : p^(r-1)*p=p^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hmin,Nat.div_eq_of_eq_mul_left hp.pos hr'.symm] at hu
  have h1 := Nat.mul_le_mul_left (p^(r-1)) hp'
  rw [hr'] at h1
  omega

set_option exponentiation.threshold 4000 in
theorem top_3591 {p k : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^3591<3*3^(k+1)) : a (3^k*p^3591) ≠ 1 := by
  intro he
  have hu := strict_top_gap hp hp' (by decide : 2 ≤ 3591) hl he
  obtain ⟨b,hb,hs,_⟩ := tall_fine (j:=7) hp (by omega) (by decide : 2 ≤ 3591)
    (by decide) hp' hl he
  have hb0 : 0 < b := by
    have h1 := Nat.le_self_pow (by decide : 3591-1 ≠ 0) p
    by_contra! h
    rw [show b=0 by omega,pow_zero] at hs
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
  have hf := front_3591 hp' hc hb hs
  have hi := inner_endpoint (r:=3589) hp (by omega) (by omega) he
  rw [hi.2] at hf
  have hg := endpoint_3591 hc hb (hi.1.le.trans (Nat.le_succ _)) hu
  exact big_nonzero hc (stride_cancel (by positivity) hf hg)

theorem top_pair {p k r : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=423) := by
  obtain ⟨hc,h⟩ := top_three_left hp hp' hr hl he
  exact ⟨hc,by rcases h with h|h|rfl;exact .inl h;exact .inr h;exact (top_3591 hp hp' hc hl he).elim⟩
#print axioms top_pair
