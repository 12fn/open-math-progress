import TightSpin4
namespace FourSquareRefinement.Cornacchia
variable {n : ℕ}

def Strong (n : ℕ) :=
  ∃ f : Spin, Spin.Tight n f ∧ ∀ p q : Point, f.Fixed p q → Test n p q

theorem strongIff (hs : Squarefree n) (hl : 64<n) :
    Good n ↔ Basic n ∨ Strong n := by
  constructor
  · intro hg
    by_cases he : Basic n
    · exact .inl he
    obtain ⟨f,ht,v,hc,hxy,hn⟩ := Spin.tightOfGood (by omega) hg
    refine .inr ⟨f,ht,?_⟩
    intro p q hp
    obtain ⟨a,b,hab⟩ := hp.full.2.2.2 v hc
    apply (test_iff hs hl ht.small hp).mpr
    refine ⟨?_,a,b,by rw [hab,hn],by unfold sign; rwa [hab]⟩
    by_contra! h₅
    obtain ⟨hpos,hunit,_⟩ := smallBound hl ht.small hp
    apply he
    apply smallD (a:=a) (b:=b) hp.pos hp.middle hpos h₅ hunit hp.bound
    rw [← hn,← hab,Point.norm_comb]; unfold F; ring
  rintro (he|⟨f,ht,h⟩)
  · exact direct he
  exact (exactSearch hs hl).mpr (.inr ⟨f,ht.small,h⟩)

theorem strongPrime [Fact n.Prime] (ho : n%4=3) (hl : 64<n) :
    Good n ↔ Basic n ∨ ∃ f : Spin, Spin.Tight n f ∧
      ∀ p q : Point, f.Fixed p q → PairTest n p q := by
  have hp : Nat.Prime n := Fact.out
  rw [strongIff hp.squarefree hl]
  refine or_congr_right (exists_congr (fun f => and_congr_right (fun hf =>
    forall_congr' (fun p => forall_congr' (fun q => ?_)))))
  exact forall_congr' (fun hb => primeTest ho hl hf.small hb)

end FourSquareRefinement.Cornacchia
