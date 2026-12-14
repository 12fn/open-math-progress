import RotatePencil
namespace FourSquareRefinement.Pencil
variable {n : ℕ} {a b c h k X t M W : ℤ}

lemma detPos (c : ℤ) (hk : k≠0) : 0 < det c k := by unfold det; positivity

lemma normIdentity (t X c k : ℤ) :
    (k*t+c*X)^2+(c*t-k*X)^2=det c k*(t^2+X^2) := by unfold det; ring

lemma axisIdentity (hpy : c^2+h^2=k^2) (ht : c*t-k*X=shift a b h k)
    (hm : M=k*t+c*X) : det c k*(X+b)=c*M-h*(k*a+h*b) := by
  unfold shift at ht
  unfold det
  linear_combination -k*ht-c*hm+b*hpy

lemma fromEllipse (hpy : c^2+h^2=k^2) (hk : k≠0)
    (hc : IsCoprime c k) (he : ellipse a b c h k M W)
    (ht : det c k ∣ k*M+c*shift a b h k)
    (hx : det c k ∣ c*M-k*shift a b h k)
    (hs : 0 ≤ b*(c*M-h*(k*a+h*b))) :
    ∃ X t Z, sphere a b X t W Z ∧ 0 ≤ b*(X+b) := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨X,hx⟩ := hx
  have hd := detPos c hk
  have hu : c*t-k*X=shift a b h k := by
    apply mul_left_cancel₀ hd.ne'
    unfold det at *
    linear_combination -c*ht+k*hx
  have hm : M=k*t+c*X := by
    apply mul_left_cancel₀ hd.ne'
    unfold det at *
    linear_combination k*ht+c*hx
  obtain ⟨Z,hz⟩ := rotateSum hpy hk hc hu
  refine ⟨X,t,Z,⟨?_,hz⟩,?_⟩
  · unfold ellipse at he
    have hi := normIdentity t X c k
    rw [← hm,hu] at hi
    apply mul_left_cancel₀ hd.ne'
    linear_combination he-hi
  rw [← axisIdentity hpy hu hm,mul_left_comm] at hs
  exact nonneg_of_mul_nonneg_right hs hd

lemma sector (hpy : c^2+h^2=k^2) (he : ellipse a b c h k M W)
    (hb : 0 ≤ b) (ho : 0 ≤ -h*(k*a+h*b)) (hl : c^2*(a^2-b^2) ≤ (h*a+k*b)^2) :
    0 ≤ b*(c*M-h*(k*a+h*b)) := by
  have hdet : 0 ≤ det c k := by unfold det; positivity
  have hc : (c*M)^2 ≤ c^2*(det c k*a^2-shift a b h k^2) := by
    rw [← he,mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hdet (sq_nonneg W)]) (sq_nonneg c)
  have hid : (h*(k*a+h*b))^2-c^2*(det c k*a^2-shift a b h k^2)=
      det c k*((h*a+k*b)^2-c^2*(a^2-b^2)) := by
    unfold det shift
    rw [show c^2=k^2-h^2 by linarith]
    ring
  apply mul_nonneg hb
  nlinarith only [hc,hid,ho,mul_nonneg hdet (sub_nonneg.mpr hl)]

end FourSquareRefinement.Pencil
