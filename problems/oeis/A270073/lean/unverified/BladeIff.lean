import BladeFrame
namespace FourSquareRefinement.Blade
open FourSquareRefinement.Frame
variable {n : ℕ} {r s : ℤ}

def signs (b : Bool) : ℤ := if b then 6 else -6
def grid (b : Bool) (p : Frame) : Grid := if b then plus p else minus p
def test (b : Bool) (r s : ℤ) (f : Spin) (p : Frame) :=
  Inc f (coords (signs b) (2*r) (2*s) (grid b p))
def cap (b : Bool) : ℤ := if b then 448 else 768
def FromLine (n : ℕ) (b : Bool) (r s : ℤ) :=
  ∃ f : Spin, 0 < wt f ∧ wt f^2 ≤ cap b*n ∧
    ∃ p, test b r s f p ∧ Ready n p b

theorem plusIff (hpos : 0<n) (hn : (n:ℤ)=r^2+6*s^2) :
    Good n ↔ FromLine n true r s := by
  constructor
  · intro hg
    obtain ⟨p,hp,hr⟩ := (readyOfGood hg).1
    obtain ⟨hs,ha⟩ := plusArea hpos hn hp hr
    obtain ⟨f,hf,hb,hw⟩ := necessary hs ((plusRel hn).mpr hp)
    exact ⟨f,hb,by simp only [cap,if_true]; linarith,p,hf,hr⟩
  rintro ⟨f,hp,_,p,hf,hr⟩
  exact ofReadyPlus ((plusRel hn).mp (sufficient hf hp)) hr

theorem minusIff (hpos : 0<n) (hn : (n:ℤ)=6*s^2-r^2) (hb : r^2 ≤ 4*s^2) :
    Good n ↔ FromLine n false r s := by
  constructor
  · intro hg
    obtain ⟨p,hp,hr⟩ := (readyOfGood hg).2
    obtain ⟨hs,ha⟩ := minusArea hpos hn hb hp hr
    obtain ⟨f,hf,hb,hw⟩ := necessary hs ((minusRel hn).mpr hp)
    exact ⟨f,hb,by simp [cap]; linarith,p,hf,hr⟩
  rintro ⟨f,hp,_,p,hf,hr⟩
  exact ofReadyMinus ((minusRel hn).mp (sufficient hf hp)) hr

end FourSquareRefinement.Blade
#print axioms FourSquareRefinement.Blade.plusIff
#print axioms FourSquareRefinement.Blade.minusIff
