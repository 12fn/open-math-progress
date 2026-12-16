import ExchangeK4
namespace FourSquareRefinement.Spin
variable {p : Point} {f g : Spin} {n : ℕ}

lemma oddResidue (hp : f.Produces g p) (ho : ¬paired f) (hn : p.N%4=3)
    (hk : f.K%2=1) : f.K%8=3 := by
  obtain ⟨hb,hd⟩ := bothOdd hp ho hn hk
  have hb' : f.b^4%8=1 := by have := powers f.b; omega
  have hd' : f.d^4%8=1 := by have := powers f.d; omega
  unfold K at hk ⊢
  have h₁ := powers (f.a*f.b+f.c*f.d)
  have h₂ := powers (f.a*f.b-f.c*f.d)
  have h₃ := powers f.a
  have h₄ := powers f.c
  have he := prodBit f.a f.b
  have hi := prodBit f.c f.d
  have hh : (f.a*f.b+f.c*f.d)%2=1 := by omega
  have hj : (f.a*f.b-f.c*f.d)^2%8=1 := by omega
  have hu : (f.a*f.b+f.c*f.d)^2%8=1 := by omega
  omega

lemma residue (hp : f.Produces g p) (ho : ¬paired f) (hn : p.N%4=3) :
    f.K%8=2 ∨ f.K%8=3 ∨ f.K%8=6 := by
  by_cases h : f.K%2=1
  · exact .inr (.inl (oddResidue hp ho hn h))
  have h' := notFour ho
  omega

lemma fixedDet {u v : Point} (hf : f.Fixed u v) (ho : ¬paired f) :
    u.N*v.N-(u.dot v)^2=f.K := by
  rcases hf.det with h|h
  · exact (notFour ho ⟨_,h.symm⟩).elim
  exact h


end FourSquareRefinement.Spin
