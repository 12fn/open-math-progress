import Available6
namespace FourSquareRefinement.Blade

def P (δ r s : ℤ) (f : Spin) := r*(f.a^2-δ*f.b^2)-2*δ*s*f.a*f.b
def Q (δ r s : ℤ) (f : Spin) := s*(f.a^2-δ*f.b^2)+2*r*f.a*f.b
def R (δ r s : ℤ) (f : Spin) := r*(f.c^2-δ*f.d^2)+2*δ*s*f.c*f.d
def S (δ r s : ℤ) (f : Spin) := s*(f.c^2-δ*f.d^2)-2*r*f.c*f.d
def T (δ r s : ℤ) (f : Spin) :=
  r*(f.a*f.c+δ*f.b*f.d)+δ*s*(f.a*f.d-f.b*f.c)
def W (δ r s : ℤ) (f : Spin) :=
  r*(f.a*f.d-f.b*f.c)-s*(f.a*f.c+δ*f.b*f.d)

def Chart (δ r s : ℤ) (f : Spin) (k : ℤ) (q : Grid) :=
  Inc f (coords δ (k*r) (k*s) q)

variable (δ r s : ℤ) (f : Spin)

lemma firstChart : Chart δ r s f (axis δ f).A
    ⟨0,W δ r s f,P δ r s f,-R δ r s f⟩ := by
  simp only [Chart,Inc,coords,axis,W,P,R]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma secondChart : Chart δ r s f (axis δ f).E
    ⟨-W δ r s f,0,Q δ r s f,S δ r s f⟩ := by
  simp only [Chart,Inc,coords,axis,W,Q,S]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma thirdChart : Chart δ r s f (axis δ f).U
    ⟨-P δ r s f,-Q δ r s f,0,-2*T δ r s f⟩ := by
  simp only [Chart,Inc,coords,axis,P,Q,T]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma fourthChart : Chart δ r s f (axis δ f).V
    ⟨R δ r s f,-S δ r s f,2*T δ r s f,0⟩ := by
  simp only [Chart,Inc,coords,axis,R,S,T]
  exact ⟨by ring,by ring,by ring,by ring⟩

end FourSquareRefinement.Blade
