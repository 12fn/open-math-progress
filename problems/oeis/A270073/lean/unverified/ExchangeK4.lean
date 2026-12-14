import ExchangeCenter4
namespace FourSquareRefinement.Spin
variable {p : Point} {f g : Spin} {n : ℕ}

lemma powers (x : ℤ) :
    (x%2=0 ∧ x^2%4=0 ∧ x^4%8=0) ∨ (x%2=1 ∧ x^2%8=1 ∧ x^4%8=1) := by
  have h : ∀ x : ZMod 8, (4*x=0 ∧ 2*x^2=0 ∧ x^4=0) ∨
    (4*x=4 ∧ x^2=1 ∧ x^4=1) := by decide
  have hh := h x
  have hv (u v : ℤ) (he : (u:ZMod 8)=(v:ZMod 8)) : 8 ∣ u-v :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by push_cast; rw [he,sub_self])
  rcases hh with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · have ha := hv (4*x) 0 (by push_cast; exact h1)
    have hb := hv (2*x^2) 0 (by push_cast; exact h2)
    have hc := hv (x^4) 0 (by push_cast; exact h3)
    omega
  have ha := hv (4*x) 4 (by push_cast; exact h1)
  have hb := hv (x^2) 1 (by push_cast; exact h2)
  have hc := hv (x^4) 1 (by push_cast; exact h3)
  omega

lemma notFour (ho : ¬paired f) : ¬4 ∣ f.K := by
  have hb := powers f.b
  have hd := powers f.d
  have ha := powers (f.a*f.b+f.c*f.d)
  unfold paired at ho
  unfold K
  omega

lemma prodBit (x y : ℤ) : x*y%2=0 ↔ x%2=0 ∨ y%2=0 := by
  have hp : Prime (2:ℤ) := by norm_num
  simp only [← Int.dvd_iff_emod_eq_zero,hp.dvd_mul]

lemma bothOdd (hp : f.Produces g p) (ho : ¬paired f) (hn : p.N%4=3) (hk : f.K%2=1) :
    f.b%2=1 ∧ f.d%2=1 := by
  have hf : ∀ a b c d e i j k : ZMod 2,
      ¬(b=0 ∧ d=0) → 4*a^4+b^4+4*c^4+d^4+4*(a*b-c*d)^2+(a*b+c*d)^2=1 →
      b*k-d*i=0 → a*i-b*e+c*k-d*j=0 →
      ((b*j-c*i=0 ∨ a*k-d*e=0) ∧ c*e-a*j=0) ∨ (b≠0 ∧ d≠0) := by decide
  have hne : ¬ ((f.b:ZMod 2)=0 ∧ (f.d:ZMod 2)=0) := by
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ho
  have hK : (f.K:ZMod 2)=1 := by
    rw [← sub_eq_zero,← Int.cast_one (R:=ZMod 2),← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have hw : (f.W g:ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨p.w,hp.2.2.2.2.1⟩
  have hm : (f.omegaPair g:ZMod 2)=0 := by rw [hp.1]; simp
  have hx : (p.x:ZMod 2)=((f.X g:ℤ):ZMod 2) := by rw [hp.2.1]
  have hy : (p.y:ZMod 2)=((f.Y g:ℤ):ZMod 2) := by rw [hp.2.2.1]
  have hz : (p.z:ZMod 2)=((f.Z g:ℤ):ZMod 2) := by rw [hp.2.2.2.1]
  simp only [K,omegaPair,X,Y,Z,W] at hK hw hm hx hy hz
  push_cast at hK hw hm hx hy hz
  have hu := hf _ _ _ _ _ _ _ _ hne hK hw hm
  rw [← hx,← hy,← hz] at hu
  simp only [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
  rcases hu with hu|hu
  · have sq4 (x : ℤ) : x^2%4=0 ∧ 2 ∣ x ∨ x^2%4=1 ∧ ¬2 ∣ x := by
      have := powers x
      omega
    unfold Point.N at hn
    have ha := sq4 p.x
    have hb := sq4 p.y
    have hc := sq4 p.z
    have hd := sq4 p.w
    omega
  omega

end FourSquareRefinement.Spin
