import Direction3
namespace FourSquareRefinement.Blade

variable {b : Bool} {f p q d : Spin} {r s : ℤ}

lemma multiple (hf : 0 < wt f) (hd : Dir b f d) (hp : On b 0 0 f p) :
    ∃ k, p=mul d k := by
  obtain ⟨a,c,ha,h⟩ := proportional hf hp
  obtain ⟨⟨x,y,z,w,he⟩,e,_,hu⟩ := hd
  rw [hu] at h
  simp only [mul,Spin.mk.injEq] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  let k := x*p.a+y*p.b+z*p.c+w*p.d
  have hk : a*k=c*e := by
    unfold k
    linear_combination x*h1+y*h2+z*h3+w*h4+c*e*he
  refine ⟨k,?_⟩
  have hh : mul p a=mul (mul d k) a := by
    simp only [mul,Spin.mk.injEq]
    exact ⟨by linear_combination h1-d.a*hk,by linear_combination h2-d.b*hk,
      by linear_combination h3-d.c*hk,by linear_combination h4-d.d*hk⟩
  cases p
  simpa [mul,ha] using hh

def step (p d : Spin) (k : ℤ) := p.addMul d 1 k

lemma stepRow (b : Bool) (p d : Spin) (k : ℤ) :
    row b (step p d k)=
      ⟨(row b p).A+k*(row b d).A,(row b p).E+k*(row b d).E,
       (row b p).U+k*(row b d).U,(row b p).V+k*(row b d).V⟩ := by
  cases b <;> simp [row,grid,frame,minus,plus,step,Spin.addMul] <;> ring_nf <;> simp

lemma On.stepOn (hp : On b r s f p) (hd : On b 0 0 f d) (k : ℤ) :
    On b r s f (step p d k) := by
  unfold On at *
  rw [stepRow]
  simp only [Inc,coords] at *
  obtain ⟨h1,h2,h3,h4⟩ := hp
  obtain ⟨g1,g2,g3,g4⟩ := hd
  exact ⟨by linear_combination h1+k*g1,by linear_combination h2+k*g2,
    by linear_combination h3+k*g3,by linear_combination h4+k*g4⟩

lemma On.subOn (hp : On b r s f p) (hq : On b r s f q) :
    On b 0 0 f (step q p (-1)) := by
  unfold On at *
  rw [stepRow]
  simp only [Inc,coords] at *
  obtain ⟨h1,h2,h3,h4⟩ := hp
  obtain ⟨g1,g2,g3,g4⟩ := hq
  exact ⟨by linear_combination g1-h1,by linear_combination g2-h2,
    by linear_combination g3-h3,by linear_combination g4-h4⟩

lemma param (hf : 0 < wt f) (hd : Dir b f d) (hp : On b r s f p) :
    On b r s f q ↔ ∃ k, q=step p d k := by
  constructor
  · intro hq
    obtain ⟨k,hk⟩ := multiple hf hd (hp.subOn hq)
    refine ⟨k,?_⟩
    cases q
    simp only [step,Spin.addMul,mul,Spin.mk.injEq] at *
    exact ⟨by linarith [hk.1],by linarith [hk.2.1],
      by linarith [hk.2.2.1],by linarith [hk.2.2.2]⟩
  rintro ⟨k,rfl⟩
  exact hp.stepOn hd.hom k

end FourSquareRefinement.Blade
