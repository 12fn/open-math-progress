import RotationGcd3
namespace FourSquareRefinement.Pencil

variable {a b X t W Z c h k M : ℤ}

lemma getShort (ha : a≠0) (hs : sphere a b X t W Z) :
    ∃ c h k : ℤ, c^2+h^2=k^2 ∧ k≠0 ∧ k^2 ≤ 2*a^2 ∧ IsCoprime c k ∧
      c*t-k*X=shift a b h k := by
  obtain ⟨h1,h2⟩ := hs
  have hp0 : 0 < t^2+a^2 := by positivity
  obtain ⟨m,hm⟩ := findReduced a t (X+2*b) Z
  obtain ⟨j,hj⟩ := findReduced a t (X+2*b) (-Z)
  have nz {Z m : ℤ} (he : reduced a t (X+2*b) Z m) : m≠0 := by
    obtain ⟨_,_,_,_,_,_,_,_,hk,_⟩ := he
    rw [hk] at hp0
    exact left_ne_zero_of_mul hp0.ne'
  obtain ⟨Z,m,hm,h2,hl⟩ : ∃ Z m, reduced a t (X+2*b) Z m ∧
      (X+2*b)^2+Z^2=t^2+a^2 ∧ t^2+a^2 ≤ m^2 := by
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
  unfold shift
  linear_combination -t*hc+a*hh+(X+2*b)*hk

def shortSearch (a b : ℤ) :=
  ∃ c h k M W : ℤ, c^2+h^2=k^2 ∧ k≠0 ∧ k^2≤2*a^2 ∧ IsCoprime c k ∧
    ellipse a b c h k M W ∧ det c k ∣ k*M+c*shift a b h k ∧
    det c k ∣ c*M-k*shift a b h k ∧ 0≤b*(c*M-h*(k*a+h*b))

theorem shortIff (ha : a≠0) :
    shortSearch a b ↔ ∃ X t W Z, sphere a b X t W Z ∧ 0≤b*(X+b) := by
  constructor
  · rintro ⟨c,h,k,M,W,hpy,hk,_,hc,he,ht,hx,hs⟩
    obtain ⟨X,t,Z,h1,h2⟩ := fromEllipse hpy hk hc he ht hx hs
    exact ⟨X,t,W,Z,h1,h2⟩
  rintro ⟨X,t,W,Z,hs,hb⟩
  obtain ⟨c,h,k,hpy,hk,hl,hc,ht⟩ := getShort ha hs
  refine ⟨c,h,k,k*t+c*X,W,hpy,hk,hl,hc,?_,⟨t,?_⟩,⟨X,?_⟩,?_⟩
  · unfold ellipse
    rw [← ht]
    linear_combination normIdentity t X c k+det c k*hs.1
  · rw [← ht]; unfold det; ring
  · rw [← ht]; unfold det; ring
  rw [← axisIdentity hpy ht rfl,mul_left_comm]
  exact mul_nonneg (detPos c hk).le hb

end FourSquareRefinement.Pencil
