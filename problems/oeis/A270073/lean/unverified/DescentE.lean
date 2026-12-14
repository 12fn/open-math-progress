import Euclid
namespace FourSquareRefinement.Cornacchia

def Output (R u v x y : ℤ) (p : ℤ × ℤ) : Prop :=
  p.1^2 ≤ R ∧ p.2 ≠ 0 ∧
  (∃ i j : ℤ, p.1=i*u+j*v ∧ p.2= -i*x+j*y) ∧
  ∀ i j : ℤ, (i*u+j*v)^2 ≤ R → -i*x+j*y ≠ 0 → |p.2| ≤ |-i*x+j*y|

lemma firstOutput (R u v x y : ℤ) (hR : 0 ≤ R) (hu : R < u^2) (hu' : 0 < u)
    (hv : 0 ≤ v) (hv' : v < u) (hx : 0 ≤ x) (hy : 0 < y) :
    Output R u v x y (first R u v x y) := by
  rw [first]
  split
  next h =>
    have ht := Int.emod_add_mul_ediv u v
    have hq : 0 < u/v := by nlinarith [Int.emod_lt_of_pos u h.1,h.1]
    have ho := firstOutput R v (u%v) y (x+(u/v)*y) hR h.2 h.1
      (Int.emod_nonneg _ h.1.ne') (Int.emod_lt_of_pos u h.1) hy.le (by positivity)
    obtain ⟨hb,hn,⟨i,j,he,hf⟩,hmin⟩ := ho
    refine ⟨hb,neg_ne_zero.mpr hn,⟨j,i-j*(u/v),?_,?_⟩,?_⟩
    · dsimp; rw [he]; linear_combination j*ht
    · dsimp; rw [hf]; ring
    intro a b he' hne
    have h₁ : (b+a*(u/v))*v+a*(u%v)=a*u+b*v := by linear_combination a*ht
    have h₂ : -(b+a*(u/v))*y+a*(x+(u/v)*y) = -(-a*x+b*y) := by ring
    have hm := hmin (b+a*(u/v)) a (by rwa [h₁]) (by rw [h₂]; exact neg_ne_zero.mpr hne)
    rw [h₂,abs_neg] at hm
    simpa using hm
  next h =>
    have hb : v^2 ≤ R := by by_cases hz : v=0; simp [hz,hR]; exact le_of_not_gt (fun hh => h ⟨by omega,hh⟩)
    refine ⟨hb,hy.ne',⟨0,1,by simp,by simp⟩,fun i j hh hn => ?_⟩
    simpa [abs_of_pos hy] using last hu hu' hv hx hy hh hn
termination_by u.toNat
decreasing_by omega

end FourSquareRefinement.Cornacchia
