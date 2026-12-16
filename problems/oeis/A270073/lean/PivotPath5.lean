import PivotReduce5
namespace FourSquareRefinement.PivotMin
open River Spin Sector

lemma change_step (s : State) (f : Spin) (i : Bool) :
    change s (shear f i)=step (change s f) i := by
  cases i <;> simp [step,shear,change,nextVal] <;> and_intros <;> ring

lemma build_action (s : State) (a b c d : ℤ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (he : a*b-c*d=1) : ∃ l, run s l=change s ⟨a,b,c,d⟩ := by
  rcases dominates ha hb hc hd he with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨l,hl⟩ := build_action s (a-d) b (c-b) d (by omega) hb (by omega) hd
      (by linear_combination he)
    exact ⟨l++[true],by rw [append,hl,← change_step];simp [shear]⟩
  · obtain ⟨l,hl⟩ := build_action s a (b-c) c (d-a) ha (by omega) hc (by omega)
      (by linear_combination he)
    exact ⟨l++[false],by rw [append,hl,← change_step];simp [shear]⟩
  exact ⟨[],by cases s;simp [run,change]⟩
termination_by (a+b+c+d).toNat
decreasing_by all_goals omega

end FourSquareRefinement.PivotMin
