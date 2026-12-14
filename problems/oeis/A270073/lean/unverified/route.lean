
namespace Frame

def NegativeTest (n : ℕ) : Prop :=
  ∃ r s e g h : ℤ, ∃ w : List Move, (n:ℤ) = 6*s^2-r^2 ∧ e ≠ 0 ∧
    g^2+h^2=2*e^2 ∧ Test n ((axis e g h).act w) ((origin e g h s r).act w) (2*e)

def PositiveTest (n : ℕ) : Prop :=
  ∃ u v e g h : ℤ, ∃ w : List Change, (n:ℤ) = u^2+6*v^2 ∧ e ≠ 0 ∧
    g^2+2*h^2=e^2 ∧ PlusTest n ((direction e g h).walk w) ((anchor e g h u v).walk w) e

lemma ofNegativeTest {n : ℕ} (ht : NegativeTest n) : Good n := by
  obtain ⟨r,s,e,g,h,w,hn,he,hg,hc⟩ := ht
  exact byRotation hn he hg w hc

lemma ofPositiveTest {n : ℕ} (ht : PositiveTest n) : Good n := by
  obtain ⟨u,v,e,g,h,w,hn,he,hg,hc⟩ := ht
  exact byPositiveRotation hn he hg w hc

end Frame

theorem geometricReduction
    (hpos : ∀ p m : ℕ, MinimalFailure p m → p.Prime → PrimeRestriction p m →
      p%24=7 → Frame.PositiveTest p)
    (hneg : ∀ p m : ℕ, MinimalFailure p m → p.Prime → PrimeRestriction p m →
      p%24=23 → Frame.NegativeTest p)
    (hc : ∀ n m : ℕ, MinimalFailure n m → ¬n.Prime → AngleRestriction n →
      MissingSlices n → BinaryFamily n) (n : ℕ) : Good n := by
  refine remainingCase ?_ n
  intro k m hk ha _ _
  by_cases hp : k.Prime
  · have hr := primeRestrictionOfFailure hk hp
    apply familyOfGood
    rcases hr.2.2 with ⟨h₁,_⟩|⟨h₂,_⟩
    · exact Frame.ofPositiveTest (hpos k m hk hp hr h₁)
    · exact Frame.ofNegativeTest (hneg k m hk hp hr h₂)
  exact hc k m hk hp ha (missingOfFailure hk.failure)
