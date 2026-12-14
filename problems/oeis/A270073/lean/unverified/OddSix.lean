import RankOne
namespace FourSquareRefinement.Boost

lemma oddSix {H : ℕ} {m l : ℤ} (he : m^2+6*l^2=H) (h : H%8=7) :
    m%2=1 ∧ l%2=1 := by
  have he' := congrArg (fun t : ℤ => (t:ZMod 8)) he
  push_cast at he'
  rw [← ZMod.natCast_mod H 8,h] at he'
  have ho : ∀ a b : ZMod 8, a^2+6*b^2=↑(7:ℕ) → (a.val:ℤ)%2=1 ∧ (b.val:ℤ)%2=1 := by decide +kernel
  have hh := ho m l he'
  rw [ZMod.val_intCast,ZMod.val_intCast] at hh
  change m%8%2=1 ∧ l%8%2=1 at hh
  omega

lemma matchSix {H : ℕ} {M L X Y : ℤ} (hm : M^2+6*L^2=H) (hx : X^2+6*Y^2=H)
    (h : H%8=7) (h₁ : ¬12 ∣ M-X) (h₂ : ¬12 ∣ M+X) :
    ∃ g h k t : ℤ, M=3*g*h+2*k*t ∧ L=g*t-k*h ∧
      (H:ℤ)=(3*g^2+2*k^2)*(3*h^2+2*t^2) := by
  have h₃ : (3:ℤ) ∣ (M+X)*(M-X) := ⟨2*(Y^2-L^2),by linarith⟩
  obtain ⟨hm',hl'⟩ := oddSix hm h
  obtain ⟨hx',hy'⟩ := oddSix hx h
  rw [← hm]
  rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_or_dvd h₃ with ha|ha
  · exact compareProd (hm.trans hx.symm) (by omega) (by omega) (by omega) h₂
  · exact compareProd (X:= -X) (Y:=Y) (by rw [neg_sq,hm,hx]) (by omega)
      (by omega) (by omega) (by omega)

end FourSquareRefinement.Boost
