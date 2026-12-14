import TallFront
open Finset OMA.S_oeis_a268298
namespace A268298

lemma tall_front {p k j b w r L W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hj : 0 < j) (ht : 3^(k+1)=3^(b+j))
    (hl : p^(r-1) ≤ 3^b) (hg : 2*p^r<3*3^(k+1)) (hr : 2 ≤ r)
    (h1 : 2*3^w*L<r) (h2 : r≤2*3^w*(L+1))
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W) :
    inner p (r-2) (3^(k+1)) 1 * ((p:ℤ)^(2*3^w*W)-1) ≡
      -((↑(3^(k+1):ℕ):ℤ)*(p:ℤ)^r)*↑(sumWeights W L)
       [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  have hx : (3:ℤ) ∣ (p:ℤ)^(2*3^w)-1 := by
    have h : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
    have h' := ((h.pow 2).trans (by decide : (2:ℤ)^2 ≡ 1 [ZMOD 3])).pow (3^w)
    rw [one_pow,← pow_mul] at h'
    exact h'.symm.dvd
  rw [stride_inner hr,sum_mul,sumWeights_eq,Nat.cast_sum,mul_sum]
  apply (stride_range (f:=fun i => G (3^(k+1)*p^(r-i)) (p^i)*((p:ℤ)^(2*3^w*W)-1))
    (by positivity) h1 h2 (tall_off hp hp' hc hw hw' hg)).trans
  apply Int.ModEq.sum
  intro i hi
  have hi' : i+1 ≤ L := mem_range.mp hi
  exact tall_term hp.one_lt (by positivity) hj ht hl hw hw' hx (by omega)
    ((Nat.mul_le_mul_left _ hi').trans_lt h1) (hd _ (by omega) hi')
#print axioms tall_front

lemma tall_fine {p r k j : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 2 ≤ r)
    (hj : 5 ≤ 3^j) (hpj : 3^(j+1) ≤ p)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    ∃ b : ℕ, 3^(k+1)=3^(b+j) ∧ p^(r-1) ≤ 3^b ∧ 3^j*(p^r+1-3^(k+1)) ≤ 3^(k+1) := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rwa [hmin]) hl he).2
  have hr' : p^(r-1)*p=p^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hmin,Nat.div_eq_of_eq_mul_left hp.pos hr'.symm] at hu
  rw [pow_succ'] at hpj
  have h1 := Nat.mul_le_mul_left (p^(r-1)) hpj
  rw [hr'] at h1
  have hpos := pow_pos hp.pos (r-1)
  have ht : 3^j*p^(r-1) ≤ 3^(k+1) := by nlinarith only [h1,hl,Nat.zero_le (3^(k+1))]
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp
    ((Nat.le_mul_of_pos_right _ hpos).trans ht)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm j b] at hb
  refine ⟨b,by rw [hb],?_,?_⟩
  · rw [hb,pow_add 3 b,mul_comm (3^b)] at ht
    exact (Nat.mul_le_mul_left_iff (by positivity : 0 < 3^j)).mp ht
  have h2 := Nat.mul_le_mul_left (3^j) hu.le
  have h3' := Nat.mul_le_mul_right (p^(r-1)) hj
  have h4 : p^r+1 ≤ (p^r+1-3^(k+1))+3^(k+1) := by omega
  nlinarith only [h1,h2,h3',h4,hu]
#print axioms tall_fine
