import Plain
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c k v q r j : ℕ}

theorem two_shape (hm : m%2=1) (hs : sigma c m=2) :
    ∃ p v : ℕ, p.Prime ∧ valid c p ∧ plain c v ∧ m=p*v^2 := by
  obtain ⟨p,j,r,hp,hv,hj,hd,rfl,he⟩ := peel_pos hm (show 1 < sigma c m by omega)
  rw [hs] at he
  have hh := Int.le_of_dvd (show (0:ℤ)<2 by decide) (show (j+1:ℤ) ∣ 2 from ⟨_,he⟩)
  have : j=1 := by omega
  subst j
  norm_num at he
  obtain ⟨v,rfl,hh⟩ := plain_of_one (odd_dvd hm (dvd_mul_left ..)) (show sigma c r = 1 by omega)
  exact ⟨p,v,hp,hv,hh,by rw [pow_one]⟩

theorem monomial (hp : p.Prime) (hv : valid c p) (ht : v%2=1) (hh : plain c v)
    (j : ℕ) : sigma c (p^j*v^2) = j+1 := by
  have ho : p%2=1 := by unfold valid at hv; split at hv <;> omega
  rw [sigma_powers hp ho (fun hd => hh _ hp (hp.dvd_of_dvd_pow hd) hv) (modtwo ht _),
    s,if_pos hv,plain_sq ht hh,mul_one]

theorem mixed_value (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hv : valid c p) (hw : valid c q) (ht : v%2=1) (hh : plain c v)
    (j : ℕ) : sigma c (p^j*q*v^2) = (j+1:ℤ)*2 := by
  have ho : p%2=1 := by unfold valid at hv; split at hv <;> omega
  have hr : q%2=1 := by unfold valid at hw; split at hw <;> omega
  have hd : ¬p ∣ q*v^2 := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    exact hh _ hp (hp.dvd_of_dvd_pow h) hv
  have he := monomial hq hw ht hh 1
  norm_num at he
  rw [mul_assoc,sigma_powers hp ho hd (by rw [Nat.mul_mod,hr,modtwo ht]),
    s,if_pos hv,he]

theorem four_shape (hm : m%2=1) (hs : sigma c m=4) :
    (∃ p v : ℕ, p.Prime ∧ valid c p ∧ plain c v ∧ m=p^3*v^2) ∨
    (∃ p q v : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ valid c p ∧ valid c q ∧
      plain c v ∧ m=p*q*v^2) := by
  obtain ⟨p,j,r,hp,hv,hj,hd,rfl,he⟩ := peel_pos hm (show 1 < sigma c m by omega)
  rw [hs] at he
  have hh := Int.le_of_dvd (show (0:ℤ)<4 by decide) (show (j+1:ℤ) ∣ 4 from ⟨_,he⟩)
  have : j≤3 := by omega
  have hr := odd_dvd hm (dvd_mul_left ..)
  interval_cases j <;> norm_num at he
  · obtain ⟨q,v,hq,hw,hh,rfl⟩ := two_shape hr (show sigma c r=2 by omega)
    exact .inr ⟨p,q,v,hp,hq,fun h => hd (h ▸ dvd_mul_right ..),hv,hw,hh,by rw [pow_one,mul_assoc]⟩
  · omega
  · obtain ⟨v,rfl,hh⟩ := plain_of_one hr (show sigma c r=1 by omega)
    exact .inl ⟨p,v,hp,hv,hh,rfl⟩

def allSplit (c m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → valid c p

theorem no_plain (hm : allSplit c m) (hd : v ∣ m) (hh : plain c v) : v=1 := by
  by_contra h
  obtain ⟨q,hq,hdq⟩ := Nat.exists_prime_and_dvd h
  exact hh q hq hdq (hm q hq (hdq.trans hd))

theorem prime_two (hm : m%2=1) (ha : allSplit c m) (hs : sigma c m=2) : m.Prime := by
  obtain ⟨p,v,hp,_,hh,rfl⟩ := two_shape hm hs
  have := no_plain ha ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)) hh
  simpa [this] using hp

end A262954.Twist
