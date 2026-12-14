import Split
namespace FourSquareRefinement.Spin

def Patch (n : ℕ) :=
  ∃ p : Point, p.Q=0 ∧ 0 ≤ p.x*p.y ∧ p.N=n ∧ (Split p ∨ Terminal p)

lemma pointOfGood {n : ℕ} (h : Good n) :
    ∃ p : Point, p.Q=0 ∧ 0 ≤ p.x*p.y ∧ p.N=n := by
  obtain ⟨x,y,z,w,_,_,hn,t,ht⟩ := h
  rw [← sq] at ht
  exact ⟨⟨x,y,z,w,t⟩,sub_eq_zero.mpr ht,show (0:ℤ) ≤ x*(y:ℤ) by positivity,hn.symm⟩

lemma ofPoint {n : ℕ} {p : Point} (hq : p.Q=0) (hs : 0 ≤ p.x*p.y) (hn : p.N=n) :
    Good n := ofInt p.x p.y p.z p.w p.t hs hn.symm (sub_eq_zero.mp hq)

theorem patchCriterion {n : ℕ} (hs : Squarefree n) (hl : 64<n) : Good n ↔ Patch n := by
  constructor
  · intro hg
    obtain ⟨p,hq,hxy,hn⟩ := pointOfGood hg
    exact ⟨p,hq,hxy,hn,splitOrTerminal hq hs hn (by omega)⟩
  · rintro ⟨p,hq,hxy,hn,_⟩
    exact ofPoint hq hxy hn

def BinarySearch (n : ℕ) :=
  ∃ p q : Point, ∃ a b D : ℤ, Reduced (p.comb q a b) p q a b D ∧
    (p.comb q a b).N=n ∧ 0 ≤ (p.comb q a b).x*(p.comb q a b).y

theorem searchCriterion {n : ℕ} (hl : 0<n) : Good n ↔ BinarySearch n := by
  constructor
  · intro hg
    obtain ⟨v,hq,hxy,hn⟩ := pointOfGood hg
    obtain ⟨p,q,a,b,D,h⟩ := planeBound hq (by omega)
    exact ⟨p,q,a,b,D,by rwa [h.eqn],by rwa [h.eqn],by rwa [h.eqn]⟩
  · rintro ⟨p,q,a,b,D,h,hn,hxy⟩
    exact ofPoint (Point.cone_comb h.cp h.cq h.polar _ _) hxy hn

end FourSquareRefinement.Spin
