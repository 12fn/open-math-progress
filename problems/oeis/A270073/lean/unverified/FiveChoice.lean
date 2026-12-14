import FiveHalf
namespace FourSquareRefinement.Boost

lemma oddTimes {a b : ℤ} (ha : a%2=1) (hb : b%2=1) : (a*b)%2=1 := by
  rw [Int.mul_emod,ha,hb]; decide

lemma fiveChoice {n : ℕ} (hn : n%4=1) (h : IsSquare (-5 : ZMod n))
    {d : ℕ} (hd : d ∣ n) (hr : d%4=3) (j : ℤ) :
    ∃ x y : ℤ, x^2+5*y^2=n ∧ x%2=j%2 := by
  obtain ⟨e,rfl⟩ := hd
  rw [Nat.mul_mod,hr] at hn
  obtain ⟨a,b,ha,ha',hb⟩ := coFive hr (by
    simpa only [map_neg,map_ofNat] using h.map (ZMod.castHom (dvd_mul_right d e) (ZMod d)))
  obtain ⟨c,f,hc,hc',hf⟩ := coFive (by omega : e%4=3) (by
    simpa only [map_neg,map_ofNat] using h.map (ZMod.castHom (dvd_mul_left e d) (ZMod e)))
  have h₁ := oddTimes ha' hc'
  have h₂ := oddTimes hb hf
  have h₃ := oddTimes ha' hf
  have h₄ := oddTimes hb hc'
  have hex : ∃ x y : ℤ, a*c-5*(b*f)=2*x ∧ a*f+b*c=2*y := by
    exact ⟨(a*c-5*(b*f))/2,(a*f+b*c)/2,by omega,by omega⟩
  obtain ⟨x,y,hx,hy⟩ := hex
  have hh := congrArg₂ (fun r s : ℤ => r*s) ha hc
  rw [Nat.cast_mul]
  have he : x^2+5*y^2=(d:ℤ)*e := by
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination hh-(a*c-5*(b*f)+2*x)*hx-5*(a*f+b*c+2*y)*hy
  by_cases h : x%2=j%2
  · exact ⟨x,y,he,h⟩
  refine ⟨x+5*(b*f),y-b*c,?_,by omega⟩
  linear_combination he-5*(b*f)*hx+5*(b*c)*hy

theorem bothFive {n : ℕ} (hn : n%4=1) (h : IsSquare (-5 : ZMod n)) :
    (∀ j : ℤ, ∃ x y : ℤ, x^2+5*y^2=n ∧ x%2=j%2) ↔ ∃ d : ℕ, d ∣ n ∧ d%4=3 := by
  constructor
  · intro hall
    obtain ⟨x,y,hxy,hx⟩ := hall 0
    obtain ⟨z,w,hzw,hz⟩ := hall 1
    exact classFive hxy hzw (by omega)
  · rintro ⟨d,hd,hr⟩
    exact fiveChoice hn h hd hr

end FourSquareRefinement.Boost
#print axioms FourSquareRefinement.Boost.bothFive
