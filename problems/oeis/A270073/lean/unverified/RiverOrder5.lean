import RiverGood5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

lemma dominates (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : a*b-c*d=1) :
    (d≤a ∧ b≤c ∧ 0<b+d) ∨ (a≤d ∧ c≤b ∧ 0<a+c) ∨
    (a=1 ∧ b=1 ∧ c=0 ∧ d=0) := by
  have ha' : 0<a := by nlinarith
  have hb' : 0<b := by nlinarith
  by_cases h : a≤d
  · have h' : c≤b := by nlinarith
    exact .inr (.inl ⟨h,h',by omega⟩)
  rcases le_or_gt b c with h₁|h₁
  · exact .inl ⟨by omega,h₁,by omega⟩
  have h₁' : c+1≤b := by omega
  have h' : d+1≤a := by omega
  have hs : b+d≤1 := by
    nlinarith only [he,mul_le_mul_of_nonneg_right h' hb,mul_le_mul_of_nonneg_left h₁' hd]
  have hd' : d=0 := by omega
  have hb'' : b=1 := by omega
  rw [hd',hb''] at he
  exact .inr (.inr ⟨by linarith,hb'',by omega,hd'⟩)

lemma build (x y a b c d : ℤ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (he : a*b-c*d=1) : ∃ l, run (start x y) l=base x y ⟨a,b,c,d⟩ := by
  rcases dominates ha hb hc hd he with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨l,hl⟩ := build x y (a-d) b (c-b) d (by omega) hb (by omega) hd
      (by linear_combination he)
    exact ⟨l++[true],by rw [append,hl,← act];simp [shear]⟩
  · obtain ⟨l,hl⟩ := build x y a (b-c) c (d-a) ha (by omega) hc (by omega)
      (by linear_combination he)
    exact ⟨l++[false],by rw [append,hl,← act];simp [shear]⟩
  exact ⟨[],by simp [run,start,base,Sector.left,Sector.right,Sector.cross]⟩
termination_by (a+b+c+d).toNat
decreasing_by all_goals omega

end FourSquareRefinement.River
