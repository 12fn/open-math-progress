import PencilNorm3
namespace FourSquareRefinement.Pencil

def reduced (a t Y Z m : ℤ) :=
  ∃ c h k u v w : ℤ, t*Y+a*Z=m*c ∧ t*Z-a*Y=m*h ∧ t^2+a^2=m*k ∧ u*c+v*h+w*k=1

lemma mixed {a t Y Z m j : ℤ} (hs : Y^2+Z^2=t^2+a^2)
    (hm : reduced a t Y Z m) (hj : reduced a t Y (-Z) j) : t^2+a^2 ∣ m*j := by
  obtain ⟨c,h,k,u,v,w,hc,hh,hk,he⟩ := hm
  obtain ⟨C,H,K,U,V,W,hC,hH,hK,hE⟩ := hj
  have hm : u*(t*Y+a*Z)+v*(t*Z-a*Y)+w*(t^2+a^2)=m := by
    rw [hc,hh,hk]; linear_combination m*he
  have hj : U*(t*Y+a*(-Z))+V*(t*(-Z)-a*Y)+W*(t^2+a^2)=j := by
    rw [hC,hH,hK]; linear_combination j*hE
  rw [← hm,← hj]
  refine ⟨u*U*(Y^2-a^2)+u*V*(-Y*Z-t*a)+v*U*(Y*Z-t*a)+v*V*(a^2-Z^2)+
    w*(U*(t*Y+a*(-Z))+V*(t*(-Z)-a*Y)+W*(t^2+a^2))+
    W*(u*(t*Y+a*Z)+v*(t*Z-a*Y)),?_⟩
  linear_combination (-a^2*u*U-t*a*u*V-t*a*v*U+a^2*v*V)*hs

lemma findReduced (a t Y Z : ℤ) : ∃ m, reduced a t Y Z m :=
  Spin.splitTriple _ _ _

lemma bigDiv {m j K : ℤ} (_hK : 0 < K) (hm : m≠0) (hj : j≠0)
    (hd : K ∣ m*j) : K ≤ m^2 ∨ K ≤ j^2 := by
  have hu : K ≤ |m*j| := by
    apply Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hm hj))
    rcases abs_choice (m*j) with h|h <;> rw [h]
    · exact hd
    exact dvd_neg.mpr hd
  rw [abs_mul] at hu
  by_contra! hh
  nlinarith [sq_abs m,sq_abs j,sq_nonneg (|m|-|j|)]

end FourSquareRefinement.Pencil
