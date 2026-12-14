import FinalAppend
namespace FourSquareRefinement.Boost

lemma rectangular {A B C D : ℤ} (hn : A≠0) (he : A*B=C*D) :
    ∃ g h k t : ℤ, A=g*h ∧ B=k*t ∧ C=g*t ∧ D=k*h := by
  obtain ⟨g,h,t,u,v,hA,hC,hg⟩ := Spin.splitPair A C
  have hg' : g≠0 := by intro h; simp [h,hA] at hn
  have hb : h*B=t*D := by
    apply mul_left_cancel₀ hg'
    rw [← mul_assoc,← mul_assoc,← hA,← hC,he]
  refine ⟨g,h,u*D+v*B,t,hA,?_,hC,?_⟩
  · linear_combination u*hb-B*hg
  · linear_combination -v*hb-D*hg

lemma compareProd {M L X Y : ℤ} (he : M^2+6*L^2=X^2+6*Y^2)
    (ha : 6 ∣ M+X) (hb : 4 ∣ M-X) (hc : 2 ∣ Y+L) (hd : ¬12 ∣ M+X) :
    ∃ g h k t : ℤ, M=3*g*h+2*k*t ∧ L=g*t-k*h ∧
      M^2+6*L^2=(3*g^2+2*k^2)*(3*h^2+2*t^2) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hc
  let D := C-L
  have hm : M=3*A+2*B := by omega
  have hx : X=3*A-2*B := by omega
  have hl : L=C-D := by unfold D; ring
  have hy : Y=C+D := by unfold D; omega
  rw [hm,hx,hl,hy] at he
  obtain ⟨g,h,k,t,ha,hb,hc,hd⟩ := rectangular (A:=A) (B:=B) (C:=C) (D:=D)
    (by omega) (by linarith)
  rw [hm,hl,ha,hb,hc,hd]
  exact ⟨g,h,k,t,by ring,by ring,by ring⟩

end FourSquareRefinement.Boost
