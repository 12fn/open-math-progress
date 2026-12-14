import OrPreserve6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

lemma line_param [NeZero N₀] (hc : IsCoprime A (N₀:ℤ)) (hs : s^2=-(K:ZMod N₀))
    (h : A*C-B^2=K) :
    ∃ r t : ℤ, ((A*r+B:ℤ):ZMod N₀)=s ∧ A*r^2+2*B*r+C=(N₀:ℤ)*t := by
  have hcop := hc.symm
  obtain ⟨x,y,he⟩ := hc
  have hv := congrArg (fun z : ℤ => (z:ZMod N₀)) he
  push_cast at hv
  simp only [ZMod.natCast_self,mul_zero,add_zero] at hv
  let z := (s-B)*x
  have hz : (A:ZMod N₀)*z+B=s := by
    unfold z
    linear_combination (s-B)*hv
  have hr : ((A*(z.val:ℤ)+B:ℤ):ZMod N₀)=s := by
    push_cast
    rw [ZMod.natCast_zmod_val,hz]
  refine ⟨z.val,?_⟩
  have hd : (N₀:ℤ) ∣ A*(A*(z.val:ℤ)^2+2*B*z.val+C) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [show A*(A*(z.val:ℤ)^2+2*B*z.val+C)=(A*(z.val:ℤ)+B)^2+K by linear_combination h]
    rw [Int.cast_add,Int.cast_pow,hr,hs,neg_add_cancel]
  obtain ⟨t,ht⟩ := hcop.dvd_of_dvd_mul_left hd
  exact ⟨t,hr,ht⟩
end FourSquareRefinement.Oriented
