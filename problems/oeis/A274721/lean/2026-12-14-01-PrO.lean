import Check9
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def distN (n t : ℕ) := n-t + (t-n)

theorem residue_bound (n l p : ℕ) :
    (residues n l p).card ≤ l + distN n (3*p) := by
  let a := n-3*p
  let b := 3*p-n
  let t := n-a
  let s := Finset.range (l+distN n (3*p))
  have hs : residues n l p ⊆ s.image (fun i => (t+i)%(3*p)) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    cases i with
    | inl i =>
      refine Finset.mem_image.mpr ⟨b+i.val,Finset.mem_range.mpr ?_,?_⟩
      · unfold distN b
        omega
      · change (t+(b+i.val))%(3*p) = (0+i.val)%(3*p)
        have e : t + (b+i.val) = i.val + 3*p := by unfold t a b; omega
        rw [e,Nat.add_mod_right,zero_add]
    | inr i =>
      refine Finset.mem_image.mpr ⟨a+i.val,Finset.mem_range.mpr ?_,?_⟩
      · unfold distN a
        omega
      · change (t+(a+i.val))%(3*p) = (n+i.val)%(3*p)
        rw [show t+(a+i.val) = n+i.val by unfold t a; omega]
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (le_of_eq (Finset.card_range _)))

theorem period_lower (n l p k D : ℕ) :
    l - distN n (3*p) - 2*(k-p) - D ≤ periodGain n l p k D := by
  unfold periodGain
  have := residue_bound n l p
  omega

end
end OMA.A274721.Interpolation.PrimeFactor
