import Bad5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

variable [Fact q.Prime] {α : ZMod q}

lemma imag (hq : q%4=1) : ∃ i : ZMod q, i^2= -1 := by
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=q)).mpr (by omega)
  exact ⟨i,by rw [sq,hi]⟩

lemma from_bad (hq : q%4=1) (hb : bad q f) : ∃ α : ZMod q, root α ∧ line f α := by
  obtain ⟨h,ha,hc⟩ := entries hb
  by_cases hn : (f.a:ZMod q)≠0 ∨ (f.c:ZMod q)≠0
  · exact in_line h ha hc hn
  push Not at hn
  simp [hn.1,hn.2] at ha hc
  obtain ⟨i,hi⟩ := imag hq
  refine ⟨1+i,?_,by simp [line,hn.1,hn.2,ha,hc]⟩
  unfold root
  linear_combination (i^2+4*i+5)*hi

lemma root_cases (hr : root α) :
    (α-1)^2= -1 ∨ (α+1)^2= -1 := by
  have h : ((α-1)^2+1)*((α+1)^2+1)=0 := by
    unfold root at hr
    linear_combination hr
  rcases mul_eq_zero.mp h with h|h
  · left;linear_combination h
  right;linear_combination h

lemma roots {i : ZMod q} (hi : i^2= -1) (hr : root α) :
    α ∈ ({1+i,1-i,-1+i,-1-i}:Finset (ZMod q)) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases root_cases hr with h|h
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hi.symm) with h|h
    · left; linear_combination h
    right; left; linear_combination h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hi.symm) with h|h
  · right; right; left; linear_combination h
  right; right; right; linear_combination h

end FourSquareRefinement.Avoid
