import PairDiv
namespace FourSquareRefinement.Boost

variable {d e M L X Y U : ℤ}

lemma pairOfFlip (hd : 0 < d) (he : 0 < e) (hm : M%2=1) (h₂ : 2 ∣ e)
    (hp : M^2+d*e*L^2=X^2+d*e*Y^2)
    (ha : 2*d ∣ M+X) (hb : 2*e ∣ M-X) : Pairing d e M L := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  have hM : M=d*A+e*B := by linarith
  have hX : X=d*A-e*B := by linarith
  have hn : A≠0 := by
    rintro rfl
    have h : 2 ∣ M := by rw [hM,mul_zero,zero_add]; exact h₂.trans (dvd_mul_right _ _)
    omega
  have hs : 4*A*B=(Y+L)*(Y-L) := by
    apply mul_left_cancel₀ (mul_pos hd he).ne'
    rw [hM,hX] at hp
    linear_combination hp
  have hpar : 2 ∣ Y+L := by
    by_contra hf
    obtain ⟨i,hi⟩ : ∃ i, Y+L=2*i+1 := ⟨(Y+L)/2,by omega⟩
    obtain ⟨j,hj⟩ : ∃ j, Y-L=2*j+1 := ⟨(Y-L)/2,by omega⟩
    rw [hi,hj] at hs
    have : 2 ∣ (1:ℤ) := ⟨2*A*B-2*i*j-i-j,by linear_combination -hs⟩
    omega
  obtain ⟨C,hC⟩ := hpar
  let D := C-L
  have hl : L=C-D := by unfold D; ring
  have hy : Y=C+D := by unfold D; omega
  rw [hy,hl] at hs
  obtain ⟨g,h,k,t,hg,hh,hk,ht⟩ := rectangular (A:=A) (B:=B) (C:=C) (D:=D)
    hn (by linarith)
  exact ⟨g,h,k,t,by rw [hM,hg,hh]; ring,by rw [hl,hk,ht]⟩

lemma cancelTwo {d A B : ℤ} (hh : 2*d ∣ A) (ha : A=2*B) : d ∣ B := by
  obtain ⟨x,hx⟩ := hh
  exact ⟨x,by linarith⟩

lemma flipOfPair (hp : Pairing d e M L) (ha : 2*d ∣ M+U)
    (hb : 2*e ∣ M-U) (hc : IsCoprime d e) :
    ∃ X Y : ℤ, M^2+d*e*L^2=X^2+d*e*Y^2 ∧ 2*(d*e) ∣ X-U := by
  obtain ⟨g,h,k,t,hm,hl⟩ := hp
  let X := d*g*h-e*k*t
  have hm' : 2*d ∣ M+X := ⟨g*h,by rw [hm]; unfold X; ring⟩
  have hl' : 2*e ∣ M-X := ⟨k*t,by rw [hm]; unfold X; ring⟩
  refine ⟨X,g*t+k*h,by rw [hm,hl]; unfold X; ring,?_⟩
  obtain ⟨A,hA⟩ : 2 ∣ X-U := by
    have := (dvd_mul_right (2:ℤ) d).trans (dvd_sub hm' ha)
    omega
  obtain ⟨x,hx⟩ := hc.mul_dvd (cancelTwo (dvd_sub hm' ha) (by linarith : _=2*A))
    (cancelTwo (dvd_sub hb hl') (by linarith))
  exact ⟨x,by rw [hA,hx]; ring⟩

end FourSquareRefinement.Boost
