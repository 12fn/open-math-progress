import Oriented
namespace FourSquareRefinement.Path
open Point

def seed (k : ℤ) (b : Bool) : Point := if b then ⟨0,k,0,0,0⟩ else ⟨0,0,k,0,0⟩

lemma seedInfo {k : ℤ} (hk : 0 < k) (b : Bool) :
    Valid (seed k b) ∧ (seed k b).N=k^2 ∧ weight (seed k b)=k := by
  cases b <;> simp [Valid,seed,weight,Q,N,abs_of_pos hk,sq_pos_of_pos hk]

lemma sortedCases {p : Point} (hp : Valid p) (ho : Sorted p) :
    (∃ k : ℤ, ∃ b : Bool, 0 < k ∧ p=seed k b) ∨ ∃ i, Down p i := by
  obtain ⟨x,y,z,w,t⟩ := p
  simp only [Valid,Q,N] at hp
  obtain ⟨he,hxy,hp⟩ := hp
  simp only [Sorted,abs_le] at ho
  obtain ⟨hx,hy,⟨hw,hz⟩,ht⟩ := ho
  have he' := sub_eq_zero.mp he
  rcases lt_trichotomy w 0 with h|h|h
  · exact .inr (negW hx hy (by omega) h he' ht)
  · subst w
    by_cases ha : x < 2*t
    · exact .inr ⟨.a,downA hx hy (by simp) he' ha⟩
    have hx' : x=0 := by nlinarith [mul_le_mul_of_nonneg_left hy hx]
    have ht' : t=0 := by omega
    subst x t
    by_cases ha : y=0
    · subst y
      exact .inl ⟨z,false,lt_of_le_of_ne hz (by rintro rfl; norm_num at hp),rfl⟩
    by_cases hb : z=0
    · subst z
      exact .inl ⟨y,true,by omega,rfl⟩
    rcases le_or_gt y z with h|h
    · exact .inr ⟨.d,downD (by omega) h⟩
    exact .inr ⟨.g,downG (by omega) h⟩
  exact .inr (nonnegW hx hy hz h he' ht)

end FourSquareRefinement.Path
