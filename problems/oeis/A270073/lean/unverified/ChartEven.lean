import ChartScale
namespace FourSquareRefinement.Blade

lemma fourDiv {p : Spin} (h1 : 4 ∣ p.a) (h2 : 4 ∣ p.b) (h3 : 4 ∣ p.c) (h4 : 4 ∣ p.d) :
    ∃ q, p = mul q 4 := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  obtain ⟨z,hz⟩ := h3
  obtain ⟨w,hw⟩ := h4
  cases p
  exact ⟨⟨x,y,z,w⟩,by simp only [mul,Spin.mk.injEq]; exact ⟨hx,hy,hz,hw⟩⟩

lemma plusEven (A E X Y t : ℤ) (l : Grid) (h : 2 ∣ Y+t*l.V) :
    ∃ p, step (raw true ⟨A,E,2*X,2*Y⟩) (raw true l) (2*t)=mul p 4 := by
  obtain ⟨m,hm⟩ := h
  apply fourDiv <;> simp only [step,Spin.addMul,raw,if_true]
  · exact ⟨A+2*t*l.A,by ring⟩
  · exact ⟨X+E+t*l.U+2*t*l.E+m,by linear_combination 2*hm⟩
  · exact ⟨X-E+t*l.U-2*t*l.E+m,by linear_combination 2*hm⟩
  · exact ⟨-X-t*l.U+m,by linear_combination 2*hm⟩

lemma minusEven (A E X Y t : ℤ) (l : Grid) (h : 2 ∣ Y-X+A+t*(l.V-l.U)) :
    ∃ p, step (raw false ⟨A,E,2*X,2*Y⟩) (raw false l) (2*t)=mul p 4 := by
  obtain ⟨m,hm⟩ := h
  apply fourDiv <;> simp only [step,Spin.addMul,raw,Bool.false_eq_true,if_false]
  · exact ⟨X+Y+t*(l.U+l.V),by ring⟩
  · exact ⟨E+2*t*l.E+t*l.A+m,by linear_combination 2*hm⟩
  · exact ⟨E+2*t*l.E-t*l.A-m,by linear_combination -2*hm⟩
  · exact ⟨-A-t*l.A+m,by linear_combination 2*hm⟩

end FourSquareRefinement.Blade
