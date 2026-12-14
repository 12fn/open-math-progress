import FiveSplit
namespace FourSquareRefinement.Boost

lemma paritySquare (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide

lemma classFive {H : ℕ} {M L X Y : ℤ} (hm : M^2+5*L^2=H) (hx : X^2+5*Y^2=H)
    (ho : M%2≠X%2) : ∃ d : ℕ, d ∣ H ∧ d%4=3 := by
  have hd : (5:ℤ) ∣ (M+X)*(M-X) := ⟨Y^2-L^2,by linarith⟩
  have h₁ := paritySquare M
  have h₂ := paritySquare X
  have h₃ := paritySquare Y
  have h₄ := paritySquare L
  rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).dvd_or_dvd hd with h|h
  · exact diffFive hm hx h (by omega) (by omega)
  exact diffFive (X:=-X) (Y:=Y) hm (by rwa [neg_sq]) (by omega) (by omega) (by omega)

lemma coFive {n : ℕ} (hn : n%4=3) (h : IsSquare (-5 : ZMod n)) :
    ∃ a b : ℤ, a^2+5*b^2=2*n ∧ a%2=1 ∧ b%2=1 := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 5) (by omega : 0<n) (by decide) (by simpa)
  have cases := smallForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have hh := congrArg (fun x : ℤ => (x : ZMod 4)) he
    push_cast at hh
    rw [← ZMod.natCast_mod n 4,hn] at hh
    have ht : ∀ x y : ZMod 4, (↑(3:ℕ):ZMod 4) ≠ 1*x^2+2*0*x*y+5*y^2 := by decide
    exact (ht u v hh).elim
  have hp := paritySquare v
  rw [mul_one,mul_assoc (2:ℤ) u v] at he
  exact ⟨2*u+v,v,by linarith,by omega,by omega⟩

end FourSquareRefinement.Boost
