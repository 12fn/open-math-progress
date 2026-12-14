import OrientPencil
namespace FourSquareRefinement.Pencil

variable {a b X t W Z c h k M : ℤ}

lemma primitiveCop {u v w : ℤ} (he : u*c+v*h+w*k=1) (hp : c^2+h^2=k^2) :
    IsCoprime c k := by
  refine ⟨u*(1+v*h)-v^2*c,w*(1+v*h)+v^2*k,?_⟩
  linear_combination (1+v*h)*he-v^2*hp

lemma getRotation (ha : a≠0) (hs : sphere a b X t W Z) :
    ∃ c h k : ℤ, c^2+h^2=k^2 ∧ k≠0 ∧ |k| ≤ 2*a^2 ∧ IsCoprime c k ∧
      c*t-k*X=shift a b h k := by
  obtain ⟨h1,h2⟩ := hs
  obtain ⟨m,c,h,k,u,v,w,hc,hh,hk,he⟩ :=
    Spin.splitTriple (t*(X+2*b)+a*Z) (t*Z-a*(X+2*b)) (t^2+a^2)
  have hp : 0 < m*k := by rw [← hk]; positivity
  have hm := left_ne_zero_of_mul hp.ne'
  have hk' := right_ne_zero_of_mul hp.ne'
  have ht : c^2+h^2=k^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [mul_add,← mul_pow,← mul_pow,← mul_pow,← hc,← hh,← hk]
    linear_combination (t^2+a^2)*h2
  refine ⟨c,h,k,ht,hk',?_,primitiveCop he ht,?_⟩
  · have hu := Int.le_of_dvd hp (dvd_mul_left k m)
    have hv := Int.le_of_dvd hp (show -k ∣ m*k from ⟨-m,by ring⟩)
    rw [abs_le]
    constructor <;> nlinarith
  apply mul_left_cancel₀ hm
  unfold shift
  linear_combination -t*hc+a*hh+(X+2*b)*hk

def search (a b : ℤ) :=
  ∃ c h k M W : ℤ, c^2+h^2=k^2 ∧ k≠0 ∧ |k|≤2*a^2 ∧ IsCoprime c k ∧
    ellipse a b c h k M W ∧ det c k ∣ k*M+c*shift a b h k ∧
    det c k ∣ c*M-k*shift a b h k ∧ 0≤b*(c*M-h*(k*a+h*b))

theorem searchIff (ha : a≠0) :
    search a b ↔ ∃ X t W Z, sphere a b X t W Z ∧ 0≤b*(X+b) := by
  constructor
  · rintro ⟨c,h,k,M,W,hpy,hk,_,hc,he,ht,hx,hs⟩
    obtain ⟨X,t,Z,h1,h2⟩ := fromEllipse hpy hk hc he ht hx hs
    exact ⟨X,t,W,Z,h1,h2⟩
  rintro ⟨X,t,W,Z,hs,hb⟩
  obtain ⟨c,h,k,hpy,hk,hl,hc,ht⟩ := getRotation ha hs
  refine ⟨c,h,k,k*t+c*X,W,hpy,hk,hl,hc,?_,⟨t,?_⟩,⟨X,?_⟩,?_⟩
  · unfold ellipse
    rw [← ht]
    linear_combination normIdentity t X c k+det c k*hs.1
  · rw [← ht]; unfold det; ring
  · rw [← ht]; unfold det; ring
  rw [← axisIdentity hpy ht rfl,mul_left_comm]
  exact mul_nonneg (detPos c hk).le hb

end FourSquareRefinement.Pencil
