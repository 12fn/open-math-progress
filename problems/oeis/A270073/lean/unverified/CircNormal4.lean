import CircLabel4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

variable [Fact p.Prime] {q b : ℍ[ZMod p]}

lemma reduced (h : q*b=0) (hb : normSq b=0) (hr : b.re≠0) (hi : b.imI=0) :
    ∃ a : Label p, q*form p a=0 := by
  let u := b.re⁻¹ • b
  have h₁ : u.re=1 := by simp [u,hr]
  have h₂ : u.imI=0 := by simp [u,hi]
  have h₃ : normSq u=0 := by simp [u,normSq_smul,hb]
  rw [normSq_def',h₁,h₂,one_pow,zero_pow (by decide),add_zero] at h₃
  have he : u.imJ^2+u.imK^2= -1 := by linear_combination h₃
  have ht : u=chart 0 u.imJ u.imK := Quaternion.ext _ _ h₁ h₂ rfl rfl
  refine ⟨Sum.inl ⟨(u.imJ,u.imK),he⟩,?_⟩
  change q*chart 0 u.imJ u.imK=0
  rw [← ht]
  simp [u,mul_smul_comm,h]

def clear (x : ZMod p) : ℍ[ZMod p] := ⟨1,-x,0,0⟩

lemma normal (h : q*b=0) (hb : normSq b=0) (hr : b.re=1)
    (hz : b.imI=0 ∨ b.imJ=0 ∨ b.imK=0) : ∃ a : Label p, q*form p a=0 := by
  by_cases hx : 1+b.imI^2=0
  · have he : b.imI^2= -1 := by linear_combination hx
    rw [normSq_def',hr,one_pow,hx,zero_add] at hb
    have hy : b.imJ=0 ∧ b.imK=0 := by
      rcases hz with hz|hz|hz
      · simp [hz] at hx
      · simp [hz] at hb; exact ⟨hz,hb⟩
      simp [hz] at hb; exact ⟨hb,hz⟩
    refine ⟨Sum.inr ⟨b.imI,he⟩,?_⟩
    have hh : b=chart 1 0 b.imI := Quaternion.ext _ _ hr rfl hy.1 hy.2
    change q*chart 1 0 b.imI=0
    rwa [← hh]
  apply reduced (b:=b*clear b.imI)
  · rw [← mul_assoc,h,zero_mul]
  · rw [map_mul,hb,zero_mul]
  · rw [re_mul]
    simpa [clear,hr,sq] using hx
  rw [imI_mul]
  simp [clear,hr]


end FourSquareRefinement.Circle
