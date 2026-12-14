import Shape
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c k v q r j : ℕ}

theorem zero_witness (hm : m%2=1) (hs : sigma c m=0) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬valid c p ∧ m.factorization p % 2=1 := by
  rw [sigma_formula hm, euler,prod_eq_zero_iff] at hs
  obtain ⟨p,hp,he⟩ := hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨p,hp,hd,?_⟩
  unfold s pairWeight at he
  split_ifs at he <;> simp_all <;> omega

theorem split_times_sq (hk : allSplit c k) (hm : (k*v^2)%2=1) :
    sigma c (k*v^2) ≠ 0 := by
  intro h
  obtain ⟨p,hp,hd,hn,he⟩ := zero_witness hm h
  have hkd : ¬p ∣ k := fun e => hn (hk p hp e)
  have hn' : k*v^2 ≠ 0 := by omega
  rw [Nat.factorization_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hkd,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he
  omega

theorem split_nonzero (hm : m%2=1) (ha : allSplit c m) : sigma c m ≠ 0 := by
  intro h
  obtain ⟨p,hp,hd,hn,_⟩ := zero_witness hm h
  exact hn (ha p hp hd)

theorem zero_odd (hp : p.Prime) (hn : ¬valid c p) (ho : p%2=1)
    (hm : m%2=1) (hd : ¬p ∣ m) (hj : j%2=1) : sigma c (p^j*m)=0 := by
  rw [sigma_powers hp ho hd hm]
  simp [s,hn,pairWeight,hj]

theorem two_mod (hm : (p*v^2)%8=1) : p%8=1 ∧ v%2=1 := by
  have ho := odd_dvd (show (p*v^2)%2=1 by omega)
    ((dvd_pow_self v (by decide : 2 ≠ 0)).trans (dvd_mul_left ..))
  rw [Nat.mul_mod,sqmod ho,mul_one,Nat.mod_mod] at hm
  exact ⟨hm,ho⟩

theorem four_mod (hm : (p*q*v^2)%8=1) : p%8=q%8 ∧ v%2=1 := by
  obtain ⟨h,hv⟩ := two_mod hm
  have hp := odd_dvd (show (p*q)%2=1 by omega) (dvd_mul_right ..)
  have hd : (p*(p*q))%8=p%8 := by rw [Nat.mul_mod p (p*q),h,mul_one,Nat.mod_mod]
  rw [← mul_assoc, ← sq, Nat.mul_mod,sqmod hp,one_mul,Nat.mod_mod] at hd
  exact ⟨hd.symm,hv⟩

theorem primepow_split (hp : p.Prime) (hv : valid c p) (j : ℕ) :
    allSplit c (p^j) := by
  intro q hq hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]

theorem pair_split (hp : p.Prime) (hq : q.Prime) (hv : valid c p) (hw : valid c q) :
    allSplit c (p*q) := by
  intro r hr hd
  rcases hr.dvd_mul.mp hd with h|h
  · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp h]
  · rwa [(Nat.prime_dvd_prime_iff_eq hr hq).mp h]

theorem four_zero (hm : m%8=1) (hs : sigma c m=4) (hz : sigma k m=0) :
    ∃ p q v : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%8=(if c=1 then 5 else 3) ∧
      q%8=(if c=1 then 5 else 3) ∧ plain c v ∧ m=p*q*v^2 := by
  have ho : m%2=1 := by omega
  rcases four_shape ho hs with ⟨p,v,hp,hv,_,rfl⟩|⟨p,q,v,hp,hq,hn,hv,hw,ht,rfl⟩
  · have h := (two_mod hm).1
    rw [show p^3=p^2*p by ring,Nat.mul_mod,sqmod (by unfold valid at hv; split at hv <;> omega),
      one_mul,Nat.mod_mod] at h
    exact (split_times_sq (primepow_split hp (show valid k p from .inl h) _) ho hz).elim
  · have h := (four_mod hm).1
    rcases hv with h₁|h₁
    · exact (split_times_sq (pair_split hp hq (.inl h₁) (.inl (h.symm.trans h₁))) ho hz).elim
    · exact ⟨p,q,v,hp,hq,hn,h₁,h.symm.trans h₁,ht,rfl⟩
end A262954.Twist
