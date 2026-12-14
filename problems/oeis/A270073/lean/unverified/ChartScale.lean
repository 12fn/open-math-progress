import GridCharts
namespace FourSquareRefinement.Blade

variable {b : Bool} {f p q : Spin} {r s t u k : ℤ}

lemma dilateOn (hk : k≠0) : On b (k*r) (k*s) f (mul p k) ↔ On b r s f p := by
  have h : row b (mul p k)=times (row b p) k := by
    cases b <;> simp [row,grid,frame,plus,minus,mul,times] <;> ring_nf <;> simp
  unfold On
  rw [h]
  simp only [Inc,coords,times]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ hk
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  rintro ⟨h1,h2,h3,h4⟩
  exact ⟨by linear_combination k*h1,by linear_combination k*h2,
    by linear_combination k*h3,by linear_combination k*h4⟩

lemma On.mixOn (hp : On b r s f p) (hq : On b t u f q) (k : ℤ) :
    On b (r+k*t) (s+k*u) f (step p q k) := by
  unfold On at *
  rw [stepRow]
  simp only [Inc,coords] at *
  obtain ⟨h1,h2,h3,h4⟩ := hp
  obtain ⟨g1,g2,g3,g4⟩ := hq
  exact ⟨by linear_combination h1+k*g1,by linear_combination h2+k*g2,
    by linear_combination h3+k*g3,by linear_combination h4+k*g4⟩

lemma Chart.rawOn {l : Grid} (h : Chart (signs b) r s f k l) :
    On b (4*(k*r)) (4*(k*s)) f (raw b l) := by
  rw [On,rowRaw]
  simp only [Chart,Inc,coords,times] at h ⊢
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨by linear_combination 8*h1,by linear_combination 8*h2,
    by linear_combination 8*h3,by linear_combination 8*h4⟩

def Origin (b : Bool) (r s : ℤ) (f : Spin) (k : ℤ) := ∃ p, On b (k*r) (k*s) f p

lemma Origin.mix (h : Origin b r s f k) (h' : Origin b r s f t) (z : ℤ) :
    Origin b r s f (k+z*t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨_,by rw [add_mul,add_mul, mul_assoc z,mul_assoc z]; exact hp.mixOn hq z⟩

lemma Chart.correct {l : Grid} (h : Chart (signs b) r s f k l)
    (t : ℤ) (hp : ∃ p, step (raw b l) (raw b (axis (signs b) f)) (2*t)=mul p 4) :
    Origin b r s f k := by
  obtain ⟨p,hp⟩ := hp
  refine ⟨p,(dilateOn (by decide : (4:ℤ)≠0)).mp ?_⟩
  rw [← hp]
  exact h.rawOn.stepOn (onRaw (axisInc _ _)) _

end FourSquareRefinement.Blade
