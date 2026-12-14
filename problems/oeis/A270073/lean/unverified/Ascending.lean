import Axes
namespace FourSquareRefinement.Path
open Point

def jump (p : Point) (i : Step) (s : Orient) := rotate (move p i) s

inductive Reach (k : ℤ) : ℕ → Point → Prop
  | base (b : Bool) (s : Orient) : Reach k 0 (rotate (seed k b) s)
  | step {j : ℕ} {p : Point} (h : Reach k j p) (i : Step) (s : Orient)
      (hs : 0 ≤ (jump p i s).x*(jump p i s).y)
      (hn : p.N < (jump p i s).N) (hw : weight p < weight (jump p i s)) :
      Reach k (j+1) (jump p i s)

lemma reach {p : Point} (hp : Valid p) : ∃ k j, 0 < k ∧ Reach k j p := by
  obtain ⟨s,ho⟩ := sortPoint hp
  rcases sortedCases (rotValid hp s) ho with ⟨k,b,hk,he⟩|⟨i,hi⟩
  · refine ⟨k,0,hk,?_⟩
    simpa only [← he,rotateTwice] using Reach.base (k:=k) b s
  let v := move (rotate p s) i
  have hj : jump v i s=p := by rw [jump]; simp only [v,invol,rotateTwice]
  have hn : v.N < p.N := hi.2.1.trans_eq (invariants p s).2.2.1
  have hw : weight v < weight p := hi.2.2.trans_eq (invariants p s).2.2.2
  obtain ⟨k,j,hk,hr⟩ := reach (p:=v) (moveValid (rotValid hp s) hi)
  refine ⟨k,j+1,hk,?_⟩
  exact hj ▸ hr.step i s (by rw [hj]; exact hp.2.1) (hj.symm ▸ hn) (hj.symm ▸ hw)
termination_by p.N.toNat
decreasing_by
  change v.N.toNat < p.N.toNat
  have := hp.2.2
  omega

lemma Reach.valid {k : ℤ} {j : ℕ} {p : Point} (h : Reach k j p) (hk : 0 < k) :
    Valid p ∧ k+j ≤ weight p := by
  induction h with
  | base b s =>
    obtain ⟨hv,_,hw⟩ := seedInfo hk b
    exact ⟨rotValid hv s,by rw [(invariants _ _).2.2.2,hw]; simp⟩
  | @step j p h i s hs hn hw ih =>
    obtain ⟨⟨hq,_,hp⟩,hl⟩ := ih
    exact ⟨⟨by rw [jump,(invariants _ _).1,moveQ,hq],hs,hp.trans hn⟩,by omega⟩

end FourSquareRefinement.Path
