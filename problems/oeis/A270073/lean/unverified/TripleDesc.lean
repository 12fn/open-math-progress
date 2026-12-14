import TripleFour
namespace FourSquareRefinement.Triple

lemma descend {A B H d m : ℤ} (h : A^2+d*B^2=m^2*H) (hm : 0 < m)
    (hd : d=1 ∨ d=3) : ∃ x y : ℤ, H=x^2+d*y^2 := by
  obtain ⟨i,hi⟩ := Path.rounded hm.ne' A
  obtain ⟨j,hj⟩ := Path.rounded hm.ne' B
  rw [mul_comm i m] at hi
  rw [mul_comm j m] at hj
  let k := m*(H+(i^2+d*j^2))-2*(A*i+d*B*j)
  have he : m*k=(A-m*i)^2+d*(B-m*j)^2 := by
    unfold k
    linear_combination -h
  have hk : 0 ≤ k := by
    apply nonneg_of_mul_nonneg_right _ hm
    rw [he]
    have : 0 ≤ d := by omega
    positivity
  rcases eq_or_lt_of_le hk with hz|hz
  · rw [← hz,mul_zero] at he
    have ha : A=m*i := by rcases hd with rfl|rfl <;> nlinarith [sq_nonneg (B-m*j)]
    have hb : B=m*j := by rcases hd with rfl|rfl <;> nlinarith [sq_nonneg (A-m*i)]
    refine ⟨i,j,?_⟩
    apply mul_left_cancel₀ (sq_pos_of_pos hm).ne'
    rw [ha,hb] at h
    linear_combination -h
  rcases lt_or_ge k m with hlt|hlt
  · exact descend (shrinkNorm (i:=i) (j:=j) h) hz hd
  rcases hd with rfl|rfl
  · nlinarith
  exact edgeFour (i:=i) (j:=j) h hm (by nlinarith) (by nlinarith)
termination_by m.toNat
decreasing_by
  change k.toNat < m.toNat
  omega

lemma convertNorm {U V H X Y d : ℤ} (h : H=U^2-3*V^2) (h' : H=X^2+d*Y^2) :
    (U*X-H)^2+3*d*(V*Y)^2=(U-X)^2*H := by
  linear_combination d*Y^2*h-(U^2-H)*h'

end FourSquareRefinement.Triple
