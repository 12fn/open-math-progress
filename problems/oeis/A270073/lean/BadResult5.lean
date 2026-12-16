import BadLine5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

def res (v : Point) :=
  ((v.w-v.t)^2+(v.z-v.t)^2)*((v.w+v.t)^2+(v.z+v.t)^2)

lemma res_pos (hq : v.Q=0) (hx : 0<v.x*v.y) : 0<res v := by
  unfold res
  unfold Q at hq
  apply mul_pos
  · nlinarith [sq_nonneg (v.z-v.w),sq_nonneg (v.z+v.w-2*v.t)]
  nlinarith [sq_nonneg (v.z-v.w),sq_nonneg (v.z+v.w+2*v.t)]

variable [Fact q.Prime] {α : ZMod q}

lemma constraint (h : f.Produces g v) (hl : line f α) :
    2*(v.w:ZMod q)-2*α*v.t+α^2*v.z=0 := by
  have ho : (f.omegaPair g : ZMod q)=0 := by rw [h.1];simp
  have hw : (f.W g : ZMod q)=2*(v.w:ZMod q) := by rw [h.2.2.2.2.1];push_cast;rfl
  rw [← hw,← h.2.2.2.2.2,← h.2.2.2.1]
  unfold omegaPair at ho
  unfold W T Z
  push_cast at ho ⊢
  rw [hl.1,hl.2] at ho ⊢
  linear_combination -α*ho

lemma res_div (hq : q%4=1) (h : f.Produces g v) (hb : bad q f) :
    (q:ℤ) ∣ res v := by
  obtain ⟨α,hr,hl⟩ := from_bad hq hb
  have he := constraint h hl
  have h₂ := Circle.two_ne (Fact.out : q.Prime) (by omega)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,res]
  push_cast
  rcases root_cases hr with hi|hi
  · apply mul_eq_zero_of_left
    have hu : (v.w:ZMod q)-v.t= -(α-1)*(v.z-v.t) := by
      apply mul_left_cancel₀ h₂
      linear_combination he-(v.z:ZMod q)*hi
    rw [hu,mul_pow,neg_sq,hi];ring
  apply mul_eq_zero_of_right
  have hu : (v.w:ZMod q)+v.t=(α+1)*(v.z+v.t) := by
    apply mul_left_cancel₀ h₂
    linear_combination he-(v.z:ZMod q)*hi
  rw [hu,mul_pow,hi];ring

end FourSquareRefinement.Avoid
