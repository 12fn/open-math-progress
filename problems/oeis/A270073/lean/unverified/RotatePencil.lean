import PencilPrime3
namespace FourSquareRefinement.Pencil
variable {n : ℕ} {a b X Z W t : ℤ}

def sphere (a b X t W Z : ℤ) :=
  X^2+t^2+W^2=a^2 ∧ (X+2*b)^2+Z^2=t^2+a^2

lemma sphereBound (h : sphere a b X t W Z) : b^2 ≤ a^2 := by
  obtain ⟨h1,h2⟩ := h
  nlinarith [sq_nonneg (X+b),sq_nonneg W,sq_nonneg Z]

lemma sphereGood (hn : (n:ℤ)=a^2+3*b^2) (h : sphere a b X t W Z)
    (hs : 0≤b*(X+b)) : Good n := by
  obtain ⟨h1,h2⟩ := h
  have hZ := Boost.paritySquare Z
  have hW := Boost.paritySquare W
  have he : Z^2-W^2=2*(t^2-2*b*(X+b)) := by linear_combination h2-h1
  obtain ⟨z,hz⟩ : 2 ∣ Z+W := by omega
  obtain ⟨w,hw⟩ : 2 ∣ Z-W := by omega
  simp only [show Z=z+w by omega,show W=z-w by omega] at h1 h2 he
  exact ofInt (X+b) (2*b) z w t (by linarith) (by linarith) (by linarith)

variable {c h k M : ℤ}

def det (c k : ℤ) := k^2+c^2
def shift (a b h k : ℤ) := h*a+2*k*b
def ellipse (a b c h k M W : ℤ) :=
  M^2+det c k*W^2=det c k*a^2-shift a b h k^2

lemma rotateSum (hpy : c^2+h^2=k^2) (hk : k≠0)
    (hc : IsCoprime c k) (ht : c*t-k*X=shift a b h k) :
    ∃ Z, (X+2*b)^2+Z^2=t^2+a^2 := by
  unfold shift at ht
  have hx : k*(X+2*b)=c*t-h*a := by linarith
  have hd : k ∣ c*(h*t+c*a) := ⟨h*(X+2*b)+k*a,by linear_combination -h*hx+a*hpy⟩
  obtain ⟨Z,hz⟩ := hc.symm.dvd_of_dvd_mul_left hd
  refine ⟨Z,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hk)
  rw [mul_add,← mul_pow,← mul_pow,hx,← hz]
  linear_combination (t^2+a^2)*hpy

end FourSquareRefinement.Pencil
