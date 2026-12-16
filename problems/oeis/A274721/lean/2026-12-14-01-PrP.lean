import PrO
import Quad
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem quad_gain {a b w : ℕ} (ha : a+p+w ≤ l) (hb : b+p+w ≤ l)
    (hw : w ≤ p) (e : a+2*p = n+b) :
    w ≤ gain n l p := by
  let s := Finset.univ.image (quad ha hb)
  have hs : s.card = 4*w := by
    unfold s
    rw [Finset.card_image_of_injective _ (quad_inj ha hb hw)]
    simp [Four]
    omega
  let t := Finset.univ.image (fun j : Fin w => (a+j.val)%p)
  have ht : t.card ≤ w := Finset.card_image_le.trans (by simp)
  have sub : (s.image fun i => exponent n i % p) ⊆ t := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,hj⟩ := quad_mod ha hb e u
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm⟩
  have h := (Finset.card_le_card sub).trans ht
  have g : loss n p s ≤ gain n l p := Finset.le_sup (Finset.mem_univ s)
  rw [loss,hs,Fintype.card_fin] at g
  omega

theorem gain_lower (n l p : ℕ) : min p (l-p-distN n (2*p)) ≤ gain n l p := by
  by_cases h : min p (l-p-distN n (2*p)) = 0
  · rw [h]; omega
  unfold distN at *
  apply quad_gain (a:=n-2*p) (b:=2*p-n) <;> omega

end
end OMA.A274721.Interpolation.PrimeFactor
