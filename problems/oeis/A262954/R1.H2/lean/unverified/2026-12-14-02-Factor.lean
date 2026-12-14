import Euler
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

noncomputable def d (p j : ℕ) : ℤ :=
  if p%8=1 then (j+1:ℤ)*eps p^j else pairWeight (usign p) j

theorem sqmod (ho : p%2=1) : p^2%8=1 := by
  have := square_cases p
  omega

theorem modpow (h : p%8=1) (j : ℕ) : p^j%8=1 := by
  rw [Nat.pow_mod,h,one_pow]; decide

theorem modtwo (ho : p%2=1) (j : ℕ) : p^j%2=1 := by
  rw [Nat.pow_mod,ho,one_pow]; decide

theorem reduce_sq (ho : p%2=1) (t : ℕ) (ht : p*(p*t)%8=1) : t%8=1 := by
  rw [← mul_assoc,← sq,Nat.mul_mod,sqmod ho,one_mul,Nat.mod_mod] at ht
  exact ht

theorem delta_powers (hp : p.Prime) (ho : p%2=1) (hd : ¬ p ∣ m)
    (j : ℕ) (he : (p^j*m)%8=1) :
    delta (p^j*m) = d p j * delta m ∧ (d p j ≠ 0 → m%8=1) := by
  unfold d
  split
  · rename_i h
    rw [Nat.mul_mod,modpow h,one_mul,Nat.mod_mod] at he
    refine ⟨split_power hp.pos hd (eps_sq hp h) ?_ j,fun _ => he⟩
    intro i
    apply one_rec hp h
    rw [Nat.mul_mod,modpow h,he]
  · rename_i h
    refine ⟨pair_power (Good := fun t => t%8=1) hp.pos hd
      (fun _ ht => other_rec hp h ht) (reduce_sq ho) j he,?_⟩
    intro hne
    have hj : j%2=0 := by
      by_contra hj
      simp [pairWeight,hj] at hne
    have h : p^j%8=1 := by
      rw [show j = 2*(j/2) by omega,pow_mul]
      exact modpow (sqmod ho) _
    rw [Nat.mul_mod,h,one_mul,Nat.mod_mod] at he
    exact he

theorem delta_formula (hm : m%8=1) : delta m = euler d m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₁ : m=1
    · subst m
      simp [delta_one,euler]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    have hn : m ≠ 0 := by omega
    have ho := odd_dvd (show m%2=1 by omega) hd
    have hh := delta_powers hp ho (Nat.not_dvd_ordCompl hp hn) (m.factorization p)
      (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hm)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hh
    rw [hh.1,peel d hp hd hn]
    by_cases h : d p (m.factorization p) = 0
    · rw [h,zero_mul,zero_mul]
    · rw [ih _ (shorter hp hd hn) (hh.2 h)]

def s (c p j : ℕ) : ℤ := if valid c p then (j+1:ℤ) else pairWeight 1 j

theorem sigma_powers (hp : p.Prime) (ho : p%2=1) (hd : ¬ p ∣ m)
    (hm : m%2=1) (c j : ℕ) : sigma c (p^j*m) = s c p j * sigma c m := by
  unfold s
  split
  · rename_i h
    have hr (i : ℕ) := sigma_rec hp ho (show (p^i*m)%2=1 by rw [Nat.mul_mod,modtwo ho,hm]) c
    simp only [chi,if_pos h,one_mul,show (1:ℤ)+1=2 by norm_num] at hr
    simpa only [one_pow,mul_one] using (split_power (f:=sigma c) (s:=1) hp.pos hd (by decide)
      (by simpa using hr) j)
  · rename_i h
    refine pair_power (Good:=fun n => n%2=1) hp.pos hd ?_ ?_ j
      (by rw [Nat.mul_mod,modtwo ho,hm])
    · intro t ht
      have h₁ := sigma_rec hp ho (odd_dvd ht (dvd_mul_left ..)) c
      simp [chi,h] at h₁ ⊢
      split_ifs at * <;> omega
    · exact fun t ht => odd_dvd ht (dvd_trans (dvd_mul_left t p) (dvd_mul_left ..))

theorem sigma_formula (hm : m%2=1) (c : ℕ) : sigma c m = euler (s c) m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₁ : m=1
    · subst m
      simp [sigma,chi,valid,euler]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    have hn : m ≠ 0 := by omega
    have hc := odd_dvd hm (Nat.ordCompl_dvd m p)
    have hh := sigma_powers hp (odd_dvd hm hd) (Nat.not_dvd_ordCompl hp hn) hc c (m.factorization p)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hh
    rw [hh,peel (s c) hp hd hn,ih _ (shorter hp hd hn) hc]

end A262954.Twist
