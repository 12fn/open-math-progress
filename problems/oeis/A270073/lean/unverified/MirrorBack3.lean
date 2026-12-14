import Mirror3
namespace FourSquareRefinement.Pencil

variable {a b X t W Z c h k M : ℤ}

lemma mirrorShort (ha : a≠0) (hs : mirror a b X Z t W) :
    ∃ c h k : ℤ, c^2+h^2=k^2 ∧ k≠0 ∧ k^2 ≤ 2*(a^2+b^2) ∧ IsCoprime c k ∧
      c*t-k*X=h*a := by
  obtain ⟨h2,h1,_⟩ := hs
  have hp0 : 0 < t^2+a^2 := by positivity
  obtain ⟨m,hm⟩ := findReduced a t X Z
  obtain ⟨j,hj⟩ := findReduced a t X (-Z)
  have nz {Z m : ℤ} (he : reduced a t X Z m) : m≠0 := by
    obtain ⟨_,_,_,_,_,_,_,_,hk,_⟩ := he
    rw [hk] at hp0
    exact left_ne_zero_of_mul hp0.ne'
  obtain ⟨Z,m,hm,h2,hl⟩ : ∃ Z m, reduced a t X Z m ∧
      X^2+Z^2=t^2+a^2 ∧ t^2+a^2 ≤ m^2 := by
    rcases bigDiv hp0 (nz hm) (nz hj) (mixed h2 hm hj) with h|h
    · exact ⟨Z,m,hm,h2,h⟩
    exact ⟨-Z,j,hj,by rwa [neg_sq],h⟩
  obtain ⟨c,h,k,u,v,w,hc,hh,hk,he⟩ := hm
  have hp : 0 < m*k := by rw [← hk]; positivity
  have hm := left_ne_zero_of_mul hp.ne'
  have hk' := right_ne_zero_of_mul hp.ne'
  have ht : c^2+h^2=k^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [mul_add,← mul_pow,← mul_pow,← mul_pow,← hc,← hh,← hk]
    linear_combination (t^2+a^2)*h2
  refine ⟨c,h,k,ht,hk',?_,primitiveCop he ht,?_⟩
  · have hsq : (t^2+a^2)^2=m^2*k^2 := by rw [hk,mul_pow]
    have hl' : k^2 ≤ t^2+a^2 := by
      apply le_of_mul_le_mul_left _ hp0
      rw [← sq,hsq]
      exact mul_le_mul_of_nonneg_right hl (sq_nonneg k)
    nlinarith
  apply mul_left_cancel₀ hm
  linear_combination -t*hc+a*hh+X*hk

theorem mirrorIff (ha : a≠0) :
    (∃ X Z t W, mirror a b X Z t W) ↔
    ∃ c h k M W : ℤ, c^2+h^2=k^2 ∧ k≠0 ∧ k^2 ≤ 2*(a^2+b^2) ∧ IsCoprime c k ∧
      mirrorTest a b c h k M W := by
  constructor
  · rintro ⟨X,Z,t,W,hm⟩
    obtain ⟨c,h,k,hpy,hk,hl,hc,ht⟩ := mirrorShort ha hm
    refine ⟨c,h,k,k*t+3*c*X,W,hpy,hk,hl,hc,?_,⟨t,?_⟩,⟨X,?_⟩,?_⟩
    · rw [show 3*h^2*a^2=3*(h*a)^2 by ring,← ht]
      unfold md
      linear_combination (k^2+3*c^2)*hm.2.1
    · unfold md
      linear_combination -3*c*ht
    · unfold md
      linear_combination k*ht
    rw [show c*(k*t+3*c*X)-k*h*a=md c k*X by unfold md; linear_combination k*ht,mul_pow]
    exact mul_le_mul_of_nonneg_left hm.2.2 (sq_nonneg _)
  rintro ⟨c,h,k,M,W,hpy,hk,_,hc,he⟩
  obtain ⟨X,Z,t,hm⟩ := mirrorFrom hpy hk hc he
  exact ⟨X,Z,t,W,hm⟩

end FourSquareRefinement.Pencil
#print axioms FourSquareRefinement.Pencil.mirrorIff
