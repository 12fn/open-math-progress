import RotorFinish4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

lemma unity {u : ℤ × ℍ[ℤ]} (h : Terminal n s u) (hs : s<n.minFac) : u.1=1 := by
  have h₁ := h.positive
  have h₂ := h.upper
  by_contra hh
  have hx : (u.1.toNat:ℤ)=u.1 := by omega
  have hd : (u.1.toNat:ℤ) ∣ (n:ℤ) := hx.symm ▸ h.divides
  have hl := Nat.minFac_le_of_dvd (show 2≤u.1.toNat by omega) (Int.natCast_dvd_natCast.mp hd)
  omega

lemma start (hs : 0<s) (ht : normSq t=(n:ℤ)*s) (hu : s<n.minFac) :
    normSq (reduce n s t).2=n := by
  have h := finish hs ht
  rw [h.norm,unity h hu,mul_one]

lemma seed (n : ℕ) : ∃ v : ℍ[ℤ], normSq v=n := by
  obtain ⟨x,y,z,w,h⟩ := Nat.sum_four_squares n
  refine ⟨⟨x,y,z,w⟩,?_⟩
  apply (normSq_def' _).trans
  change (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2+(w:ℤ)^2=_
  exact_mod_cast h

def accepts (w : ℍ[ℤ]) : Prop :=
  0≤w.re*w.imI ∧ IsSquare (w.re*w.imI+2*w.imJ*w.imK)

lemma good_of (hw : normSq w=n) (h : accepts w) : Good n := by
  obtain ⟨h₁,u,h₂⟩ := h
  exact ofInt w.re w.imI w.imJ w.imK u h₁ (by rw [← hw,normSq_def']) (by rwa [sq])

lemma from_good (h : Good n) : ∃ w : ℍ[ℤ], normSq w=n ∧ accepts w := by
  obtain ⟨x,y,z,w,_,_,h₁,h₂⟩ := h
  exact ⟨⟨x,y,z,w⟩,(normSq_def' _).trans h₁.symm,mul_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg y),h₂⟩


end FourSquareRefinement.Rotor
