import GridRow
namespace FourSquareRefinement.Blade
variable {b : Bool} {f p d : Spin}

def Primitive (d : Spin) := ∃ x y z w : ℤ, x*d.a+y*d.b+z*d.c+w*d.d=1
def Dir (b : Bool) (f d : Spin) :=
  Primitive d ∧ ∃ e : ℤ, e≠0 ∧ raw b (axis (signs b) f)=mul d e

lemma splitFour (p : Spin) : ∃ d : Spin, Primitive d ∧ ∃ e, p=mul d e := by
  obtain ⟨m,i,j,k,u,v,w,ha,hb,hc,h⟩ := Spin.splitTriple p.a p.b p.c
  obtain ⟨e,l,r,x,y,hl,hr,he⟩ := Spin.splitPair m p.d
  refine ⟨⟨l*i,l*j,l*k,r⟩,⟨x*u,x*v,x*w,y,?_⟩,e,?_⟩
  · dsimp only
    linear_combination x*l*h+he
  · cases p
    simp only [mul,Spin.mk.injEq] at *
    exact ⟨by rw [ha,hl]; ring,by rw [hb,hl]; ring,by rw [hc,hl]; ring,hr⟩

lemma direction (b : Bool) (hf : 0 < wt f) : ∃ d, Dir b f d := by
  obtain ⟨d,hd,e,he⟩ := splitFour (raw b (axis (signs b) f))
  refine ⟨d,hd,e,?_,he⟩
  rintro rfl
  have hh := rowRaw b (axis (signs b) f)
  have hz : row b (mul d 0)=Grid.mk 0 0 0 0 := by
    cases b <;> simp [row,grid,frame,mul,plus,minus]
  rw [he,hz] at hh
  simp only [times,Grid.mk.injEq] at hh
  rcases axisNZ hf b with h|h <;> omega

lemma Dir.hom (hd : Dir b f d) : On b 0 0 f d := by
  obtain ⟨_,e,he,h⟩ := hd
  exact (scaleEq he).mp (by rw [← h]; exact onRaw (axisInc _ _))

lemma proportional (hf : 0<wt f) (h : On b 0 0 f p) :
    ∃ a c : ℤ, a≠0 ∧ mul p a=mul (raw b (axis (signs b) f)) c := by
  let q := row b p
  have hi : Inc f (coords (signs b) 0 0 q) := by simpa [On,q] using h
  let l := axis (signs b) f
  have hex : ∃ x y : ℤ, x≠0 ∧ times q x=times l y := by
    rcases axisNZ hf b with h|h
    · exact ⟨_,_,h,propU hi⟩
    exact ⟨_,_,h,propV hi⟩
  obtain ⟨x,y,hx,he⟩ := hex
  have hu := congrArg (raw b) he
  unfold q at hu
  rw [mulTimes,mulTimes,rawRow] at hu
  exact ⟨x*8,y,mul_ne_zero hx (by decide),by
    rw [show mul p (x*8)=mul (mul p 8) x by simp [mul,mul_assoc]]; exact hu⟩

end FourSquareRefinement.Blade
