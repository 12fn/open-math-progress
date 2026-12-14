import TwoPell6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}

lemma mul_odd (ha : a%2=1) (hb : b%2=1) : a*b%2=1 := by
  rw [Int.mul_emod,ha,hb];decide

lemma odd_of_pair (h : a*b%2=1) : a%2=1 ∧ b%2=1 := by
  rw [Int.mul_emod] at h
  by_contra hh
  rcases (by omega : a%2=0 ∨ b%2=0) with e|e <;> simp [e] at h

lemma align (ha : a%2=1) (hb : b%2=1) :
    4 ∣ a+b ∨ 4 ∣ a-b := by omega

lemma other {X Y : ℤ} (hu : u%2=1)
    (he : |u^2-X*Y*v^2|=4) (hd : 4 ∣ u*d+Y*v*b) :
    4 ∣ X*v*d+u*b := by
  have hq : 4 ∣ u^2-X*Y*v^2 := by rw [abs_eq_max_neg] at he;omega
  have hw : 4 ∣ u*(X*v*d+u*b) := by
    rw [show u*(X*v*d+u*b)=X*v*(u*d+Y*v*b)+b*(u^2-X*Y*v^2) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hq _)
  let r := X*v*d+u*b
  have hh : 4 ∣ u*(u*r) := dvd_mul_of_dvd_right hw _
  rw [← mul_assoc,← sq] at hh
  have ht : 4 ∣ u^2-1 := by have := square u;omega
  have hf : 4 ∣ (u^2-1)*r := dvd_mul_of_dvd_left ht _
  rw [sub_mul,one_mul] at hf
  change 4 ∣ r
  omega

lemma sign_choice {X Y : ℤ} (h : Pell (X*Y)) (hy : Y%2=1)
    (hb : b%2=1) (hd : d%2=1) :
    ∃ u v : ℤ, u%2=1 ∧ v%2=1 ∧ |u^2-X*Y*v^2|=4 ∧
    4 ∣ u*d+Y*v*b ∧ 4 ∣ X*v*d+u*b := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  rcases align (mul_odd hu hd) (mul_odd (mul_odd hy hv) hb) with e|e
  · exact ⟨_,_,hu,hv,he,e,other hu he e⟩
  have ht : |u^2-X*Y*(-v)^2|=4 := by rwa [neg_sq]
  have hh : 4 ∣ u*d+Y*(-v)*b := by simpa [sub_eq_add_neg] using e
  exact ⟨u,-v,hu,by omega,ht,hh,other hu ht hh⟩

end FourSquareRefinement.TwoPivot
