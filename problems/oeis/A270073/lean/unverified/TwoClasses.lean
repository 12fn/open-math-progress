import OddSix
namespace FourSquareRefinement.Boost

lemma twoResidues {H : ℕ} {g h k t : ℤ} (he : (H:ℤ)=(3*g^2+2*k^2)*(3*h^2+2*t^2))
    (hh : H%8=7) : ∃ d e : ℕ, d*e=H ∧ d%8=3 ∧ e%8=5 := by
  let d := (3*g^2+2*k^2).toNat
  let e := (3*h^2+2*t^2).toNat
  have hd : (d:ℤ)=3*g^2+2*k^2 := Int.toNat_of_nonneg (by positivity)
  have hc : (e:ℤ)=3*h^2+2*t^2 := Int.toNat_of_nonneg (by positivity)
  have hx : d*e=H := by
    apply Int.natCast_inj.mp
    rw [Nat.cast_mul,hd,hc,he]
  rw [← hx,Nat.mul_mod] at hh
  have hv {d : ℕ} {g k : ℤ} (hd : (d:ℤ)=3*g^2+2*k^2) :
      d%8=3 ∨ d%8=5 ∨ d%8%2=0 := by
    have he := congrArg (fun t : ℤ => (t:ZMod 8)) hd
    push_cast at he
    have h : ∀ x y : ZMod 8, (3*x^2+2*y^2).val=3 ∨
        (3*x^2+2*y^2).val=5 ∨ (3*x^2+2*y^2).val%2=0 := by decide +kernel
    simpa only [← he,ZMod.val_natCast] using h g k
  rcases hv hd with h|h|h
  · rw [h] at hh; exact ⟨d,e,hx,h,by omega⟩
  · rw [h] at hh; exact ⟨e,d,(mul_comm _ _).trans hx,by omega,h⟩
  exfalso
  have he' := Nat.mod_lt d (by decide : 0<8)
  interval_cases h₁ : d%8 <;> omega

lemma otherClass {H : ℕ} {M L X Y : ℤ} (hm : M^2+6*L^2=H) (hx : X^2+6*Y^2=H)
    (h : H%8=7) (h₁ : ¬12 ∣ M-X) (h₂ : ¬12 ∣ M+X) :
    ∃ d e : ℕ, d*e=H ∧ d%8=3 ∧ e%8=5 := by
  obtain ⟨g,k,t,j,_,_,he⟩ := matchSix hm hx h h₁ h₂
  exact twoResidues he h

end FourSquareRefinement.Boost
