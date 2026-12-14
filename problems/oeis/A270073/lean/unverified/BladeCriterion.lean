import BladeEllipse
namespace FourSquareRefinement.Blade

def Complements (n : ℕ) (b : Bool) (r s : ℤ) :=
  ∃ f : Spin, 0 < wt f ∧ wt f^2 ≤ cap b*n ∧ ∃ p d : Spin,
    Dir b f d ∧ On b r s f p ∧ Reduced p d ∧ cost p ≤ 2*(n:ℤ) ∧ ellipse n b p d

variable {n : ℕ} {b : Bool} {r s : ℤ} {p d f : Spin}

lemma ellipseFixed (hf : 0 < wt f) (hd : Dir b f d) (hp : On b r s f p) :
    ellipse n b p d ↔ ∃ q, test b r s f q ∧ Frame.Ready n q b := by
  rw [ellipseIff (hd.pos hf)]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨frame (step p d k),hp.stepOn hd.hom k,hitReady hk⟩
  rintro ⟨q,hq,h⟩
  obtain ⟨v,rfl,hv⟩ := fromReady h
  obtain ⟨k,rfl⟩ := (param hf hd hp).mp (show On b r s f v from hq)
  exact ⟨k,hv⟩

lemma complementIff : FromLine n b r s ↔ Complements n b r s := by
  constructor
  · rintro ⟨f,hf,hw,q,hq,hr⟩
    obtain ⟨d,hd⟩ := direction b hf
    obtain ⟨v,rfl,hv⟩ := fromReady hr
    obtain ⟨p,hp,hm,hl⟩ := centered hd hf (show On b r s f v from hq)
    refine ⟨f,hf,hw,p,d,hd,hp,hm,hl.trans ?_,(ellipseFixed hf hd hp).mpr ⟨_,hq,hr⟩⟩
    obtain ⟨l,he,_⟩ := hv
    nlinarith
  rintro ⟨f,hf,hw,p,d,hd,hp,_,_,he⟩
  exact ⟨f,hf,hw,(ellipseFixed hf hd hp).mp he⟩

theorem positive (hpos : 0<n) (hn : (n:ℤ)=r^2+6*s^2) :
    Good n ↔ Complements n true r s := (plusIff hpos hn).trans complementIff

theorem negative (hpos : 0<n) (hn : (n:ℤ)=6*s^2-r^2) (hb : r^2 ≤ 4*s^2) :
    Good n ↔ Complements n false r s := (minusIff hpos hn hb).trans complementIff

end FourSquareRefinement.Blade
#print axioms FourSquareRefinement.Blade.positive
#print axioms FourSquareRefinement.Blade.negative
