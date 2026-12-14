import Middle
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {v q r : ℕ}

theorem card_one (hm : m%2=1) (hs : sigma 1 m=1) (ha : allSplit 1 m) : m=1 := by
  obtain ⟨v,rfl,h⟩ := plain_of_one hm hs
  have := no_plain ha (dvd_pow_self _ (by decide : 2 ≠ 0)) h
  simp [this]

theorem eight_shape (hm : m%2=1) (hs : sigma 1 m=8) (ha : allSplit 1 m) :
    (∃ p : ℕ, p.Prime ∧ valid 1 p ∧ m=p^7) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ valid 1 p ∧ valid 1 q ∧ m=p^3*q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      valid 1 p ∧ valid 1 q ∧ valid 1 r ∧ m=p*q*r) := by
  obtain ⟨p,j,k,hp,hv,hj,hd,rfl,he⟩ := peel_pos hm (show 1 < sigma 1 m by omega)
  rw [hs] at he
  have hh := Int.le_of_dvd (show (0:ℤ)<8 by decide) (show (j+1:ℤ) ∣ 8 from ⟨_,he⟩)
  have : j≤7 := by omega
  have hk : allSplit 1 k := fun q hq hd => ha q hq (hd.trans (dvd_mul_left ..))
  have ho := odd_dvd hm (dvd_mul_left ..)
  interval_cases j <;> norm_num at he <;> try omega
  · rcases four_shape ho (show sigma 1 k=4 by omega) with
      ⟨q,v,hq,hw,ht,rfl⟩|⟨q,r,v,hq,hr,hne,hw,hu,ht,rfl⟩
    · have := no_plain hk ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)) ht
      have hd' : q ≠ p := by
        rintro rfl
        exact hd ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans (dvd_mul_right ..))
      exact .inr (.inl ⟨q,p,hq,hp,hd',hw,hv,by simp [this,mul_comm]⟩)
    · have := no_plain hk ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)) ht
      have hd' : p ≠ q := by rintro rfl; exact hd ((dvd_mul_right ..).trans (dvd_mul_right ..))
      have hd'' : p ≠ r := by rintro rfl; exact hd ((dvd_mul_left ..).trans (dvd_mul_right ..))
      exact .inr (.inr ⟨p,q,r,hp,hq,hr,hd',hd'',hne,hv,hw,hu,by simp [this,mul_assoc]⟩)
  · have hq := prime_two ho hk (by omega)
    exact .inr (.inl ⟨p,k,hp,hq,fun h => hd (dvd_of_eq h),hv,hk k hq (dvd_refl _),rfl⟩)
  · exact .inl ⟨p,hp,hv,by rw [card_one ho (by omega) hk,mul_one]⟩

def eightComposite (m : ℕ) :=
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%8=5 ∧ q%8=5 ∧ m=p^3*q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p%8=1 ∧ q%8=5 ∧ r%8=5 ∧ m=p*q*r)

theorem eight_zero (hm : m%8=1) (hs : sigma 1 m=8) (ha : allSplit 1 m)
    (hz : sigma 2 m=0) : eightComposite m := by
  have ho : m%2=1 := by omega
  obtain ⟨u,hu,hd,hb,_⟩ := zero_witness ho hz
  have hf := ha u hu hd
  simp [valid] at hf hb
  have hu5 : u%8=5 := by omega
  rcases eight_shape ho hs ha with
    ⟨p,hp,hv,rfl⟩ | ⟨p,q,hp,hq,hne,hv,hw,rfl⟩ | ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,hv,hw,ht,rfl⟩
  · have := (Nat.prime_dvd_prime_iff_eq hu hp).mp (hu.dvd_of_dvd_pow hd)
    subst u
    rw [Nat.pow_mod,hu5] at hm
    contradiction
  · rw [Nat.mul_mod,Nat.pow_mod] at hm
    simp [valid] at hv hw
    left
    refine ⟨p,q,hp,hq,hne,?_⟩
    have hu' : u=p ∨ u=q := (hu.dvd_mul.mp hd).imp
      (fun h => (Nat.prime_dvd_prime_iff_eq hu hp).mp (hu.dvd_of_dvd_pow h))
      (Nat.prime_dvd_prime_iff_eq hu hq).mp
    rcases hv with hv|hv <;> rcases hw with hw|hw <;> rw [hv,hw] at hm <;> try contradiction
    · grind
    · exact ⟨hv,hw,rfl⟩
  · rw [Nat.mul_mod,Nat.mul_mod p q] at hm
    have hu' : (u=p ∨ u=q) ∨ u=r := by
      rw [hu.dvd_mul,hu.dvd_mul,Nat.prime_dvd_prime_iff_eq hu hp,
        Nat.prime_dvd_prime_iff_eq hu hq,Nat.prime_dvd_prime_iff_eq hu hr] at hd
      exact hd
    right
    simp [valid] at hv hw ht
    rcases hv with hv|hv <;> rcases hw with hw|hw <;> rcases ht with ht|ht <;>
      rw [hv,hw,ht] at hm <;> try contradiction
    · grind
    · exact ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,hv,hw,ht,rfl⟩
    · exact ⟨q,p,r,hq,hp,hr,h₁.symm,h₃,h₂,hw,hv,ht,by ring⟩
    · exact ⟨r,p,q,hr,hp,hq,h₂.symm,h₃.symm,h₁,ht,hv,hw,by ring⟩
end A262954.Twist
