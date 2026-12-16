import TwinBack4
namespace FourSquareRefinement.Twin
open Pencil
variable {n : ℕ} {a b Y Z C t W c h k : ℤ}

def spin (a C Y c h k : ℤ) :=
  c^2+h^2=k^2 ∧ k≠0 ∧ k^2 ≤ max 1 (C^2+a^2) ∧ IsCoprime c k ∧ k*Y=c*C-h*a

lemma unspin (hr : spin a C Y c h k) : ∃ Z : ℤ, Y^2+Z^2=C^2+a^2 := by
  obtain ⟨hpy,hk,_,hc,hx⟩ := hr
  have ht : c*C-k*Y=shift a 0 h k := by unfold shift; linarith
  simpa only [mul_zero,add_zero] using rotateSum hpy hk hc ht

lemma short (hs : Y^2+Z^2=C^2+a^2) : ∃ c h k : ℤ, spin a C Y c h k := by
  by_cases hp : C^2+a^2=0
  · have hy : Y=0 := by nlinarith
    have ha : a=0 := by nlinarith
    have hc : C=0 := by nlinarith
    exact ⟨1,0,1,by simp [spin,hy,ha,hc]; exact ⟨1,0,by norm_num⟩⟩
  have hp0 : 0<C^2+a^2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
  obtain ⟨m,hm⟩ := findReduced a C Y Z
  obtain ⟨j,hj⟩ := findReduced a C Y (-Z)
  have nz {Z m : ℤ} (he : reduced a C Y Z m) : m≠0 := by
    obtain ⟨_,_,_,_,_,_,_,_,hk,_⟩ := he
    rw [hk] at hp0
    exact left_ne_zero_of_mul hp0.ne'
  obtain ⟨Z,m,hm,h2,hl⟩ : ∃ Z m, reduced a C Y Z m ∧
      Y^2+Z^2=C^2+a^2 ∧ C^2+a^2 ≤ m^2 := by
    rcases bigDiv hp0 (nz hm) (nz hj) (mixed hs hm hj) with h|h
    · exact ⟨Z,m,hm,hs,h⟩
    exact ⟨-Z,j,hj,by rwa [neg_sq],h⟩
  obtain ⟨c,h,k,u,v,w,hc,hh,hk,he⟩ := hm
  have hmk : 0 < m*k := by rw [← hk]; exact hp0
  have hm := left_ne_zero_of_mul hmk.ne'
  have hk' := right_ne_zero_of_mul hmk.ne'
  have ht : c^2+h^2=k^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [mul_add,← mul_pow,← mul_pow,← mul_pow,← hc,← hh,← hk]
    linear_combination (C^2+a^2)*h2
  refine ⟨c,h,k,ht,hk',?_,primitiveCop he ht,?_⟩
  · apply le_trans _ (le_max_right _ _)
    apply le_of_mul_le_mul_left _ hp0
    rw [← sq (C^2+a^2),hk,mul_pow,← hk]
    exact mul_le_mul_of_nonneg_right hl (sq_nonneg k)
  apply mul_left_cancel₀ hm
  linear_combination C*hc-a*hh-Y*hk

end FourSquareRefinement.Twin
