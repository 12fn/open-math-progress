import ExchangeMin4
namespace FourSquareRefinement.Spin
variable {p : Point} {f g : Spin} {n : ℕ}

lemma parityShift (hp : f.Produces g p) (ho : ¬paired f) :
    ∃ r : ℤ, 2 ∣ r*f.b-g.b ∧ 2 ∣ r*f.d-g.d := by
  have he : ∀ b d e j : ZMod 2, ¬ (b=0 ∧ d=0) → b*j-d*e=0 →
      (e=0 ∧ j=0) ∨ (e=b ∧ j=d) := by decide
  have hwd : (2:ℤ) ∣ f.b*g.d-f.d*g.b := ⟨p.w,hp.2.2.2.2.1⟩
  have hw := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hwd
  push_cast at hw
  have hh : ¬((f.b:ZMod 2)=0 ∧ (f.d:ZMod 2)=0) := by
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ho
  rcases he _ _ _ _ hh hw with ⟨hb,hd⟩|⟨hb,hd⟩
  · simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at hb hd
    refine ⟨0,?_,?_⟩ <;> simp only [zero_mul,zero_sub,dvd_neg] <;> assumption
  refine ⟨1,?_,?_⟩ <;> apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp <;>
    push_cast <;> simp only [one_mul,hb,hd,sub_self]

lemma nearEven (hp : f.Produces g p) (ho : ¬paired f) (hn : 0<f.H) :
    ∃ k : ℤ, paired (f.addMul g k (-1)) ∧ |f.dot g-f.H*k|≤f.H := by
  obtain ⟨r,⟨x,hb⟩,⟨y,hd⟩⟩ := parityShift hp ho
  obtain ⟨j,h1,h2⟩ := center (2*f.H) (f.dot g-r*f.H) (by omega)
  refine ⟨r+2*j,⟨⟨x+j*f.b,?_⟩,⟨y+j*f.d,?_⟩⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · simp only [addMul]; linarith
  · simp only [addMul]; linarith
  · linarith
  linarith

lemma low.height (hl : low f p) (hp : f.Produces g p) (hn : 0<p.N) :
    f.H^2 ≤ f.H*g.H-(f.dot g)^2 := by
  have hh := Hpos hp hn
  obtain ⟨k,he,hk⟩ := nearEven hp (hl.odd hp hn) hh
  have hv := hl.even (changeBasis hp k) he
  have hle := mul_le_mul_of_nonneg_left hv hh.le
  rw [heightFormula] at hle
  nlinarith [sq_abs (f.dot g-f.H*k),abs_nonneg (f.dot g-f.H*k)]


end FourSquareRefinement.Spin
