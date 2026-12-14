import FixedTest
namespace FourSquareRefinement.Cornacchia

theorem exactSearch {n : ℕ} (hs : Squarefree n) (hl : 64<n) :
    Good n ↔ Basic n ∨ Search n := by
  constructor
  · intro hg
    by_cases he : Basic n
    · exact .inl he
    obtain ⟨v,hq,hxy,hn⟩ := Spin.pointOfGood hg
    obtain ⟨f,hc,hf,hb,hK,hd,hu⟩ := Spin.shortK hq (by omega)
    have hsmall : Small n f := ⟨hf,by rwa [← hn],hK,by rwa [← hn],hu⟩
    refine .inr ⟨f,hsmall,?_⟩
    intro p q hp
    obtain ⟨a,b,hab⟩ := hp.full.2.2.2 v hc
    apply (test_iff hs hl hsmall hp).mpr
    refine ⟨?_,a,b,by rw [hab,hn],by unfold sign; rwa [hab]⟩
    by_contra! h₅
    obtain ⟨hpos,hunit,_⟩ := smallBound hl hsmall hp
    apply he
    apply smallD (a:=a) (b:=b) hp.pos hp.middle hpos h₅ hunit hp.bound
    rw [← hn,← hab,Point.norm_comb]; unfold F; ring
  · rintro (he|⟨f,hsmall,ht⟩)
    · exact direct he
    obtain ⟨p,q,hb⟩ := Spin.fixedExists hsmall.2.2.1
    obtain ⟨_,a,b,hn,hxy⟩ := (test_iff hs hl hsmall hb).mp (ht p q hb)
    have hp := hb.full.1
    have hq := hb.full.2.1
    exact Spin.ofPoint (Point.cone_comb (Spin.cone hp.choose_spec)
      (Spin.cone hq.choose_spec) (Spin.copolar hp hq) a b) hxy hn

end FourSquareRefinement.Cornacchia
#print axioms FourSquareRefinement.Cornacchia.exactSearch
