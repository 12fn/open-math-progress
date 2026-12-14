import OnceSix
namespace FourSquareRefinement.Boost

lemma oddSquares {x : ℤ} (hx : x%2=1) : x^2%8=1 := by
  have h := ZMod.val_intCast (n:=8) x
  have h₁ := ZMod.val_intCast (n:=8) (x^2)
  rw [Int.cast_pow] at h₁
  have ht : ∀ x : ZMod 8, x.val%2=1 → (x^2).val=1 := by decide
  change ((x:ZMod 8).val:ℤ)=x%8 at h
  change (((x:ZMod 8)^2).val:ℤ)=x^2%8 at h₁
  have := ht x (by omega)
  omega

lemma oddFactor {a b : ℤ} (ha : a%2=1) (hb : b%2=1) :
    ∃ d : ℕ, 2*(d:ℤ)=5*a^2+b^2 ∧ d%4=3 := by
  have h₁ := oddSquares ha
  have h₂ := oddSquares hb
  have h₃ : 0 ≤ 5*a^2+b^2 := by positivity
  exact ⟨(5*a^2+b^2).toNat/2,by omega,by omega⟩

lemma diffFive {H : ℕ} {M L X Y : ℤ} (hm : M^2+5*L^2=H) (hx : X^2+5*Y^2=H)
    (hi : 5 ∣ M+X) (ho : (M+X)%2=1) (ho' : (Y+L)%2=1) :
    ∃ d : ℕ, d ∣ H ∧ d%4=3 := by
  obtain ⟨A,hA⟩ := hi
  have hq : A*(M-X)=(Y+L)*(Y-L) := by
    apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
    rw [← mul_assoc,← hA]
    linarith
  obtain ⟨g,h,k,t,hg,hk,ht,hh⟩ := rectangular (by omega : A≠0) hq
  have h₁ : 2*M=5*(g*h)+k*t := by omega
  have h₂ : 2*L=g*t-k*h := by omega
  have h₃ : 4*(H:ℤ)=(5*g^2+k^2)*(5*h^2+t^2) := by
    linear_combination (2*M+5*(g*h)+k*t)*h₁ + 5*(2*L+g*t-k*h)*h₂ -4*hm
  have odd {a b : ℤ} (h : (a*b)%2=1) : a%2=1 ∧ b%2=1 := by
    rw [Int.mul_emod] at h
    rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;> rw [ha] at h <;> simp at h; omega
  obtain ⟨hg',hh'⟩ := odd (a:=g) (b:=h) (by omega)
  obtain ⟨hk',ht'⟩ := odd (a:=k) (b:=t) (by omega)
  obtain ⟨d,hd,hr⟩ := oddFactor hg' hk'
  obtain ⟨e,he,_⟩ := oddFactor hh' ht'
  refine ⟨d,⟨e,?_⟩,hr⟩
  rw [← hd,← he] at h₃
  apply Int.natCast_inj.mp
  rw [Nat.cast_mul]; linarith

end FourSquareRefinement.Boost
