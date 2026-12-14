import TableTest3
namespace FourSquareRefinement.Aux35
open Blade

variable {n H : ℕ} {r s M l : ℤ}

def aux (r s : ℤ) := (7*s+r)^2-20*r^2
def offset (r s : ℤ) := -8*r+14*s

lemma normSeven (ho : H%2=1) : RNorm 7 H ↔ ∃ x y : ℤ, x^2+7*y^2=H := by
  constructor
  · intro h
    obtain ⟨x,y,m,hm,he⟩ := RNorm.denom (d:=7) (h:=H) (by simpa)
    obtain ⟨n,g,rfl,hn,_,hr⟩ := Core.extract ho hm he
    obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hl,hd,h⟩ :=
      reducedOfRoot (by omega : 0<n) (by decide : (0:ℤ)<7) (by simpa using hr)
    have ha' : a ≤ 3 := by nlinarith
    have hb' : b ≤ 1 := by omega
    have ht : (a=1 ∧ b=0 ∧ c=7) ∨ (a=2 ∧ b=1 ∧ c=4) := by
      interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
    rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨g*u,g*v,by push_cast; rw [h]; ring⟩
    have : (2:ℤ) ∣ n := ⟨u^2+u*v+2*v^2,by rw [h]; ring⟩
    omega
  rintro ⟨x,y,he⟩
  exact ⟨x,y,by exact_mod_cast he⟩

lemma switch (ho : H%2=1) (he : (H:ℤ)=aux r s) :
    (∃ x y : ℤ, x^2+7*y^2=H) ↔ ∃ M l : ℤ, M^2+35*l^2=4*aux r s := by
  have h : RNorm (35*(-7)) H := by
    refine ⟨7*s+r,2*r/7,?_⟩
    have ht := congrArg (fun a : ℤ => (a:ℚ)) he
    unfold aux at ht
    push_cast at ht
    linear_combination -ht
  have hh : (H:ℚ)≠0 := by exact_mod_cast (by omega : H≠0)
  have h35 : simpleD 35 := by unfold simpleD; decide
  have h' := RNorm.switch hh (by norm_num : (35:ℚ)≠0) (by norm_num : (-7:ℚ)≠0) h
  rw [← normSeven ho,← he]
  simpa [rep4] using h'.symm.trans (show RNorm 35 H ↔ rep4 35 H from by simpa using clearNorm h35 ho)

end FourSquareRefinement.Aux35
