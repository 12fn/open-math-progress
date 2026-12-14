import Small
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {q r t : ℕ}

theorem two_primes (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp5 : p%8=5) (hq5 : q%8=5)
    {j : ℕ} (hj : j%2=1) : sigma 1 (p^j*q)=(j+1:ℤ)*2 ∧ sigma 2 (p^j*q)=0 := by
  constructor
  · simpa using mixed_value hp hq hne (Or.inr hp5 : valid 1 p) (.inr hq5) (v:=1) rfl
      (fun p hp hd => (hp.not_dvd_one hd).elim) j
  · exact zero_odd hp (by simp [valid,hp5]) (by omega) (by omega)
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)) hj

theorem composite_values (h : eightComposite m) : sigma 1 m=8 ∧ sigma 2 m=0 := by
  rcases h with ⟨p,q,hp,hq,hne,hp5,hq5,rfl⟩|⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,hv,hw,ht,rfl⟩
  · simpa using two_primes hp hq hne hp5 hq5 (by decide : 3%2=1)
  · have hh := two_primes hq hr h₃ hw ht (by decide : 1%2=1)
    norm_num at hh
    have hd : ¬p ∣ q*r := by
      rw [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hq,Nat.prime_dvd_prime_iff_eq hp hr]
      tauto
    have ho : (q*r)%2=1 := by
      rw [Nat.mul_mod,show q%2=1 by omega,show r%2=1 by omega]
    have hh' (c : ℕ) := sigma_powers hp (by omega) hd ho c 1
    norm_num [s,valid,hv] at hh'
    rw [mul_assoc,hh',hh',hh.1,hh.2]
    decide

theorem eight_iff' (he : m=8*(8*t^2)+1) (hn : ¬∃ v : ℕ, m=v^2) :
    mass m=8 ↔ m.Prime ∨ eightComposite m := by
  have hm : m%8=1 := by omega
  have ho : m%2=1 := by omega
  have ha : allSplit 1 m := by rw [he,show 8*(8*t^2)+1=1+(8*t)^2 by ring]; exact split_of_eight
  obtain ⟨h₁,h₂,h₃⟩ := bounds hm
  have hx := oriented_pos he
  have hy := mass_eq hm
  rw [abs_le] at h₃
  have hw := hy
  unfold delta at hw
  constructor
  · intro h
    by_cases hz : sigma 2 m=0
    · exact .inr (eight_zero hm (by omega) ha hz)
    have := unsq hn ho 2
    have : sigma 2 m ≠ 3 := fun h => hn (no_odd ho h)
    exact .inl (eight_two he h ha (by omega))
  · rintro (hp|hc)
    · have hd := delta_prime hp hm
      have h₅ := eps_sq hp hm
      have hh := sigma_at_prime hp hm 1
      have hk := sigma_at_prime hp hm 2
      unfold delta at hd
      have : eps m = 1 ∨ eps m = -1 := by
        have hh : (eps m-1)*(eps m+1)=0 := by nlinarith
        rcases mul_eq_zero.mp hh with h|h <;> omega
      omega
    · obtain ⟨hu,hw⟩ := composite_values hc
      omega
end A262954.Twist
