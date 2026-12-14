import UniformFront
open Finset OMA.S_oeis_a268298
namespace A268298

lemma uniform_gap {p r k j : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 2 ≤ r)
    (hj : j ≤ 7) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    81*(p^r+1-3^(k+1)) < 3^(k+1) ∧ p^(r-1)+1 < 3^(k+1) ∧
    ∃ b : ℕ, 3^(k+1)=3^(b+j) ∧ p^(r-2) ≤ 3^b := by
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

  have hp0 := hp.pos
  have hpos := pow_pos hp0 (r-1)
  refine ⟨by omega,by omega,?_⟩
  have h2 := Nat.mul_le_mul_left (p^(r-2)) hp'
  rw [← pow_succ,show r-2+1=r-1 by omega] at h2
  have hj' := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  have h3' := Nat.mul_le_mul_left (p^(r-2)) hj'
  have ht : p^(r-2)*3^j ≤ 3^(k+1) := by omega
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ (pow_pos hp0 (r-2))).trans ht)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm j b] at hb
  refine ⟨b,by rw [hb],?_⟩
  rw [hb,pow_add 3 b] at ht
  exact (Nat.mul_le_mul_right_iff (by positivity : 0 < 3^j)).mp ht
#print axioms uniform_gap
