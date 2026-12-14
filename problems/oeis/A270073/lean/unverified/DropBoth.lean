import DropSmall
namespace FourSquareRefinement.Path
open Point

lemma dropBoth {y z t : ℤ} (hy : 0 < y) (hz : 0 < z) : Drop ⟨0,y,z,0,t⟩ := by
  let p := Point.mk 0 y z 0 t
  rcases le_or_gt (y^2) (2*z^2) with h|h
  · obtain ⟨j,hj⟩ := rounded hy.ne' z
    have hj' : j^2 ≤ 4*p.N :=
      param hy.ne' (squares p).2.2.1 (show (z-j*y)^2 ≤ p.N by simp only [p,N]; nlinarith)
    have h₁ := pose p ((true,false),(false,false),false) (squares p).2.2.2.2
    refine ⟨_,(h₁.trans (glide _ j .c hj')).mono le_rfl (by decide),?_,?_⟩
    · simp [p,rotate,turn,shear]
    simp only [p,rotate,turn,shear,N]
    norm_num
    linarith
  obtain ⟨j,hj⟩ := rounded (by omega : 2*z≠0) y
  have hj' : (-j)^2 ≤ 4*p.N := by
    rw [neg_sq]
    exact param (by omega : 2*z≠0) (squares p).2.1
      (show (y-j*(2*z))^2 ≤ p.N by simp only [p,N]; nlinarith)
  have h₁ := pose p ((false,false),(true,false),false) (squares p).2.2.2.2
  refine ⟨_,(h₁.trans (glide _ (-j) .c hj')).mono le_rfl (by decide),?_,?_⟩
  · simp [p,rotate,turn,shear]
  simp [p,rotate,turn,shear,N]
  linarith [sq_nonneg z]

lemma dropSorted {p : Point} (hp : Valid p) (ho : Sorted p) :
    (∃ k : ℤ, ∃ b : Bool, 0 < k ∧ p=seed k b) ∨ Drop p := by
  rcases p with ⟨x,y,z,w,t⟩
  obtain ⟨hx,hy,hz,ht⟩ := ho
  change 0 ≤ x at hx
  change x ≤ y at hy
  change |w| ≤ z at hz
  obtain ⟨hq,_,hn⟩ := hp
  by_cases hw : w≠0
  · rcases le_total y |w| with h|h
    · exact .inr (dropSmall hq hx hy h hz hw)
    rcases eq_or_lt_of_le hx with he|he
    · subst x; exact .inr (dropZeroX hq h hz hw)
    exact .inr (dropLarge hq he hy h hz)
  simp only [ne_eq,not_not] at hw
  subst w
  rcases eq_or_lt_of_le hx with he|he
  · subst x
    simp only [Q,N,abs_zero] at hq hn hz
    have ht : t=0 := by nlinarith
    subst t
    rcases eq_or_lt_of_le hy with h|h
    · subst y
      exact .inl ⟨z,false,by nlinarith,rfl⟩
    rcases eq_or_lt_of_le hz with h'|h'
    · subst z
      exact .inl ⟨y,true,h,rfl⟩
    exact .inr (dropBoth h h')
  exact .inr (dropLarge hq he hy (by simpa using hx.trans hy) hz)

end FourSquareRefinement.Path
