import All
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c k v : ℕ}

def plain (c v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → ¬ valid c p

theorem plain_sq (hv : v%2=1) (h : plain c v) : sigma c (v^2)=1 := by
  rw [sigma_formula (modtwo hv _)]
  apply prod_eq_one
  intro p hp
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have : ¬valid c p := h p hr (hr.dvd_of_dvd_pow hd)
  simp [s, this, pairWeight, Nat.factorization_pow, Finsupp.smul_apply]

theorem plain_of_pos (hm : m%2=1) (h : plain c m) (hs : sigma c m ≠ 0) :
    ∃ v, m=v^2 ∧ plain c v := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₁ : m=1
    · exact ⟨1,by rw [h₁,one_pow],fun p hp hd => (hp.not_dvd_one hd).elim⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    have hn : m ≠ 0 := by omega
    have hc := odd_dvd hm (Nat.ordCompl_dvd m p)
    have hh := sigma_powers hp (odd_dvd hm hd) (Nat.not_dvd_ordCompl hp hn) hc c (m.factorization p)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hh
    have ht : ¬ valid c p := h p hp hd
    rw [hh] at hs
    have hj : m.factorization p % 2=0 := by
      by_contra hz
      simp [s,ht,pairWeight,hz] at hs
    obtain ⟨w,hw,_⟩ := ih _ (shorter hp hd hn) hc
      (fun q hq hdq => h q hq (hdq.trans (Nat.ordCompl_dvd m p))) (right_ne_zero_of_mul hs)
    have he : m=(p^(m.factorization p/2)*w)^2 := by
      rw [mul_pow, ← pow_mul, show m.factorization p / 2 * 2 = m.factorization p by omega,
        ← hw, Nat.ordProj_mul_ordCompl_eq_self]
    exact ⟨_,he,fun q hq hdq => h q hq (he ▸ dvd_pow hdq (by decide : 2 ≠ 0))⟩

theorem peel_pos (hm : m%2=1) (hs : 1 < sigma c m) :
    ∃ p j r : ℕ, p.Prime ∧ valid c p ∧ 0 < j ∧ ¬p ∣ r ∧ m=p^j*r ∧
      sigma c m = (j+1:ℤ) * sigma c r := by
  have h : ¬plain c m := by
    intro ht
    obtain ⟨v,rfl,hv⟩ := plain_of_pos hm ht (by omega)
    rw [plain_sq (odd_dvd hm (dvd_pow_self _ (by decide : 2 ≠ 0))) hv] at hs
    omega
  unfold plain at h
  push Not at h
  obtain ⟨p,hp,hd,hv⟩ := h
  have hn : m ≠ 0 := by omega
  have hc := odd_dvd hm (Nat.ordCompl_dvd m p)
  have hh := sigma_powers hp (odd_dvd hm hd) (Nat.not_dvd_ordCompl hp hn) hc c (m.factorization p)
  rw [Nat.ordProj_mul_ordCompl_eq_self,s,if_pos hv] at hh
  exact ⟨p,_,_,hp,hv,Nat.pos_of_ne_zero (by rw [Ne,Nat.factorization_eq_zero_iff]; tauto),
    Nat.not_dvd_ordCompl hp hn,(Nat.ordProj_mul_ordCompl_eq_self m p).symm,hh⟩

theorem plain_of_one (hm : m%2=1) (hs : sigma c m=1) : ∃ v, m=v^2 ∧ plain c v := by
  apply plain_of_pos hm _ (by omega)
  intro p hp hd hv
  have hn : m ≠ 0 := by omega
  have hc := odd_dvd hm (Nat.ordCompl_dvd m p)
  have hh := sigma_powers hp (odd_dvd hm hd) (Nat.not_dvd_ordCompl hp hn) hc c (m.factorization p)
  rw [Nat.ordProj_mul_ordCompl_eq_self,s,if_pos hv,hs] at hh
  have hj : 0 < m.factorization p := Nat.pos_of_ne_zero (by rw [Ne,Nat.factorization_eq_zero_iff]; tauto)
  have : (1:ℤ) < m.factorization p + 1 := by omega
  exact (not_lt.mpr (Int.le_of_dvd (by decide : (0:ℤ)<1) ⟨_,hh⟩)) this
end A262954.Twist
