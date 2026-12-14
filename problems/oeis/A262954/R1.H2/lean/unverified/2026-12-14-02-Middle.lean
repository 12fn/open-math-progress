import Thin
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c v q : ℕ}
open SquareSlice

def ordinary (m : ℕ) :=
  (∃ p v : ℕ, p.Prime ∧ p%8=1 ∧ eps p = -1 ∧ sevens v ∧ m=p*v^2) ∨
  (∃ p q v : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%8=5 ∧ q%8=5 ∧
     plain 1 v ∧ m=p*q*v^2)

theorem mass_eq (hm : m%8=1) : mass m = sigma 1 m + 2*sigma 2 m + delta m := by
  have ho : m%2=1 := by omega
  rw [mass,← sigma_formula ho,← sigma_formula ho,← delta_formula hm]

theorem bounds (hm : m%8=1) :
    0 ≤ sigma 2 m ∧ 2*sigma 2 m ≤ mass m ∧ |delta m| ≤ sigma 2 m := by
  refine ⟨sigma_nonneg (.inr rfl) (by omega),?_,oriented_sharp hm⟩
  rw [mass_eq hm,delta]
  omega

theorem unsq (hn : ¬∃ v : ℕ, m=v^2) (hm : m%2=1) (c : ℕ) : sigma c m ≠ 1 := by
  intro h
  obtain ⟨v,hv,_⟩ := plain_of_one hm h
  exact hn ⟨v,hv⟩

theorem simple_iff (hm : m%8=1) (hn : ¬∃ v : ℕ, m=v^2) :
    mass m=4 ↔ ordinary m := by
  have ho : m%2=1 := by omega
  obtain ⟨h₁,h₂,h₃⟩ := bounds hm
  rw [abs_le] at h₃
  have he := mass_eq hm
  constructor
  · intro h
    have := unsq hn ho 2
    by_cases hz : sigma 2 m = 0
    · right
      exact four_zero hm (show sigma 1 m=4 by omega) hz
    obtain ⟨p,v,hp,hv,ht,rfl,h₄,h₅⟩ := two_other hm (by omega) (by omega)
    exact .inl ⟨p,v,hp,hv,by omega,ht,rfl⟩
  · rintro (⟨p,v,hp,hv,heps,ht,rfl⟩|⟨p,q,v,hp,hq,hne,hp5,hq5,ht,rfl⟩)
    · have hv' := (two_mod hm).2
      have h (c : ℕ) : sigma c (p*v^2)=2 := by
        simpa using monomial hp (.inl hv) hv' (seven_plain ht c) 1
      rw [he,h,h,seven_delta ht hv' hv,delta_prime hp hv,heps]
      norm_num
    · obtain ⟨hu,hw⟩ := pair_values (c:=1) hp hq hne (.inr hp5) (.inr hq5) (four_mod hm).2 ht
        (show ¬valid 2 p by simp [valid,hp5])
      omega

def squareEdge (m : ℕ) := m.Prime ∨
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p%8=3 ∧ q%8=3 ∧ m=p*q

theorem sigma_at_prime (hp : p.Prime) (h1 : p%8=1) (c : ℕ) : sigma c p=2 := by
  simp [sigma_prime hp,chi,valid,h1]

theorem square_iff (t : ℕ) (hn : ¬∃ v : ℕ, 8*t^2+1=v^2) :
    mass (8*t^2+1)=8 ↔ squareEdge (8*t^2+1) := by
  suffices ∀ m : ℕ, m=8*t^2+1 → (mass m=8 ↔ squareEdge m) from this _ rfl
  intro m he
  rw [← he] at hn
  have hm : m%8=1 := by omega
  have ho : m%2=1 := by omega
  have ha : allSplit 2 m := by rw [he]; exact split_of_square
  have hu := split_nonzero ho ha
  have hv := unsq hn ho 2
  have hw := unsq hn ho 1
  have hx := sigma_nonneg (.inl rfl) ho
  have hy := sigma_nonneg (.inr rfl) ho
  have hs := oriented_full t
  rw [← he] at hs
  rw [mass_eq hm,delta]
  constructor
  · intro h
    by_cases hz : sigma 1 m=0
    · obtain ⟨p,q,v,hp,hq,hne,h₁,h₂,ht,rfl⟩ := four_zero hm (show sigma 2 m=4 by omega) hz
      have : v=1 := no_plain ha ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)) ht
      exact .inr ⟨p,q,hp,hq,hne,h₁,h₂,by simp [this]⟩
    exact .inl (prime_two ho ha (by omega))
  · rintro (hp|⟨p,q,hp,hq,hne,h₁,h₂,rfl⟩)
    · rw [sigma_at_prime hp hm] at hs
      rw [sigma_at_prime hp hm,sigma_at_prime hp hm]
      omega
    · have hh := pair_values (c:=2) hp hq hne (.inr h₁) (.inr h₂) (v:=1) rfl
        (show plain 2 1 from fun p hp hd => (hp.not_dvd_one hd).elim)
        (show ¬valid 1 p by simp [valid,h₁])
      simp only [one_pow,mul_one] at hh
      omega
end A262954.Twist
