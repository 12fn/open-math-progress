import ScaleCriterion
open Finset OMA.S_oeis_a268298
namespace A268298

lemma large_dvd_pow {p L r s x : ℕ} (hp : p.Prime) (hL : 0 < L) (hx : x ∣ L*p^r)
    (hl : L*p^s < x) : p^s ∣ x := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hx
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  have hi : s < i := by
    by_contra! h
    exact hl.not_ge (Nat.mul_le_mul (Nat.le_of_dvd hL hu) (Nat.pow_le_pow_right hp.pos h))
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi.le) _

lemma prime_common {p L r t : ℕ} (hp : p.Prime) (hL : 0 < L) (ht : 0 < t) (s : ℕ) :
    commonScale t (L*p^r) (t*L*p^s) (p^s) := by
  intro x y he h
  rw [mul_assoc] at h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exact ⟨large_dvd_pow hp hL ⟨y,he.symm⟩ ((Nat.le_mul_of_pos_left _ ht).trans_lt h2),
    large_dvd_pow (r:=r) hp hL ⟨x,by rw [mul_comm y,he]⟩ ((Nat.mul_lt_mul_left ht).mp h1)⟩

lemma prime_scale {k p L h s c : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L)
    (hh : 3^(k+1)*L < p^h) (hc : 4 ≤ c) (hs : 3 ≤ p^s)
    (hd : rateLimit (3^(k+1)*(L*p^(2*h+c))) (L*p^(2*h+c)) < p^s) :
    a (3^k*(L*p^(2*h+c+2*s))) ≠ 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => h3 (by rw [h];exact dvd_zero _))
  have hpow : L*p^(2*h+c+2*s) = L*p^(2*h+c)*(p^s)^2 := by
    rw [pow_add p (2*h+c),mul_comm 2 s,pow_mul,mul_assoc]
  have hfree : ¬3 ∣ L*p^(2*h+c+2*s) := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_left h3))).symm
  have hcom := prime_common (r:=2*h+c+2*s) hp hL (by positivity : 0 < 3^(k+1)) s
  rw [hpow] at hfree hcom ⊢
  apply scale_criterion hfree hd (x:=p^h) (y:=L*p^(h+c)) _ _ _ hcom
  · rw [show 2*h+c=h+(h+c) by omega,pow_add p h];ring
  · have h1 := Nat.mul_le_mul_right (p^s) (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at h1
    omega
  have h1 : 9 ≤ p^c := by
    have h' := (Nat.pow_le_pow_left hp.two_le 4).trans (Nat.pow_le_pow_right hp.pos hc)
    omega
  rw [pow_add p h]
  calc
    _ ≤ p^c*p^h := Nat.mul_le_mul_right _ h1
    _ = p^h*p^c := mul_comm _ _
    _ ≤ L*(p^h*p^c) := Nat.le_mul_of_pos_left _ hL
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^(k+1))
#print axioms prime_scale
