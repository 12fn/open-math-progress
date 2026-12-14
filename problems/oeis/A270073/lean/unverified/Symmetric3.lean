import TripleLink
namespace FourSquareRefinement.Triple
variable {r s : ℤ} {n : ℕ}

def Slice (n : ℕ) (r s : ℤ) :=
  ∃ x y w : ℤ, x+y+w=2*s ∧ x^2+y^2+w^2+(2*s-r)^2=n

theorem sliceIff (hn : (n:ℤ)=6*s^2-r^2) :
    Slice n r s ↔ ∃ x y : ℤ, aux r s=x^2+y^2 := by
  rw [← sameAux]
  constructor
  · rintro ⟨x,y,w,h,e⟩
    refine thirdFour (a:=2*x-y-w) (b:=y-w) ?_
    unfold aux
    linear_combination -6*hn-6*e+2*(x+y+w+2*s)*h
  rintro ⟨A,B,h⟩
  obtain ⟨C,hC,⟨k,hk⟩⟩ := chooseFirst h
  have he : C=2*s-3*k := by omega
  rw [he] at hC
  unfold aux at hC
  refine ⟨k+C,k+B,k-B,by omega,?_⟩
  rw [he]
  linarith

lemma ordered {x y w : ℤ} (hn : (n:ℤ)=6*s^2-r^2)
    (h : x+y+w=2*s) (e : x^2+y^2+w^2+(2*s-r)^2=n) (hx : 0 ≤ x*y) :
    Good n := by
  have hx' : x=2*s-y-w := by omega
  rw [hx'] at e
  exact ofInt x y (2*s-r) w (r-s-w) hx (by rw [hx']; linarith)
    (by rw [hx']; linarith)

lemma ofSlice (hn : (n:ℤ)=6*s^2-r^2) (hs : Slice n r s) : Good n := by
  obtain ⟨x,y,w,h,e⟩ := hs
  rcases le_or_gt 0 (x*y) with hh|hh
  · exact ordered hn h e hh
  rcases le_or_gt 0 (x*w) with hx|hx
  · exact ordered (w:=y) hn (by omega) (by linarith) hx
  have hw : 0 ≤ y*w := by
    rcases mul_neg_iff.mp hh with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases mul_neg_iff.mp hx with ⟨c,d⟩|⟨c,d⟩
    · exact mul_nonneg_of_nonpos_of_nonpos b.le d.le
    · omega
    · omega
    exact mul_nonneg b.le d.le
  exact ordered (w:=x) hn (by omega) (by linarith) hw

theorem ofTwo (hn : (n:ℤ)=6*s^2-r^2) {x y : ℤ} (h : aux r s=x^2+y^2) :
    Good n := ofSlice hn ((sliceIff hn).mpr ⟨x,y,h⟩)

end FourSquareRefinement.Triple
#print axioms FourSquareRefinement.Triple.ofTwo
