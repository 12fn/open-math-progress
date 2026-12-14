import BoundExponent
open Finset OMA.S_oeis_a268298
namespace A268298

lemma large_dvd_succ {p L r s x : ℕ} (hp : p.Prime) (hL : 0 < L) (hx : x ∣ L*p^r)
    (hl : L*p^s < x) : p^(s+1) ∣ x := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hx
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  have hi : s < i := by
    by_contra! h
    exact hl.not_ge (Nat.mul_le_mul (Nat.le_of_dvd hL hu) (Nat.pow_le_pow_right hp.pos h))
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _

lemma prime_common_succ {p L r t : ℕ} (hp : p.Prime) (hL : 0 < L) (ht : 0 < t) (s : ℕ) :
    commonScale t (L*p^r) (t*L*p^s) (p^(s+1)) := by
  intro x y he h
  rw [mul_assoc] at h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exact ⟨large_dvd_succ hp hL ⟨y,he.symm⟩ ((Nat.le_mul_of_pos_left _ ht).trans_lt h2),
    large_dvd_succ (r:=r) hp hL ⟨x,by rw [mul_comm y,he]⟩ ((Nat.mul_lt_mul_left ht).mp h1)⟩

theorem even_scale {p L k s : ℕ} (hp : p.Prime) (h3 : ¬3 ∣ L*p^(2*(s+1)))
    (ht : 9 ≤ 3^(k+1)*L) (hl : 3^(k+1)*L+3 ≤ p)
    (hd : rateLimit (3^(k+1)*L) L < p^(s+1)) :
    a (3^k*(L*p^(2*(s+1)))) ≠ 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => h3 (by rw [h,zero_mul];exact dvd_zero _))
  have hc := prime_common_succ (r:=2*(s+1)) hp hL (by positivity : 0 < 3^(k+1)) s
  rw [mul_comm 2 (s+1),pow_mul] at h3 hc ⊢
  apply scale_criterion h3 hd (one_mul L) _ (by omega) hc
  have h1 := Nat.mul_le_mul_right (p^s) hl
  have hp' := pow_pos hp.pos s
  rw [one_mul,pow_succ' p]
  rw [add_mul] at h1
  omega
#print axioms even_scale

def primeLimit (t L : ℕ) := 3*(t*L)+rateLimit (t*L) L+3

lemma prime_free_pow {p L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L) (r : ℕ) :
    ¬3 ∣ L*p^r := by
  intro h
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_left h3))).symm

theorem prime_bound_large {p L k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L)
    (hr : 0 < r) (hl : primeLimit (3^(k+1)) L ≤ p) : a (3^k*(L*p^r)) ≠ 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => h3 (by rw [h];exact dvd_zero _))
  unfold primeLimit at hl
  by_cases ht : 9 ≤ 3^(k+1)*L
  · rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
    · have hs' : 0 < s := by omega
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs'.ne'
      rw [hs,← two_mul]
      exact even_scale hp (prime_free_pow hp hp3 h3 _) ht (by omega)
        (lt_of_lt_of_le (by omega : rateLimit (3^(k+1)*L) L < p)
          (Nat.le_self_pow (by omega) _))
    rw [hs]
    by_cases h : s = 0
    · rw [h,mul_zero,zero_add,pow_one]
      apply large_prime_gap hp hL _ (by omega)
      simpa only [pow_one] using prime_free_pow hp hp3 h3 1
    exact odd_large_prime hp (by omega) hL h3 (by omega)
  have hk : k=0 := by
    by_contra h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
    have h2 := Nat.le_mul_of_pos_right (3^(k+1)) hL
    omega
  subst k
  norm_num at ht
  rw [pow_zero,one_mul]
  rcases (by omega : L=1 ∨ L=2) with rfl|rfl
  · rw [one_mul];exact prime_power hp hp3 hr
  exact twice_prime_power hp hp3 r
#print axioms prime_bound_large
