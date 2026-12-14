import Final35
namespace FourSquareRefinement

structure Barriers (n m : ℕ) : Prop where
  minimal : MinimalFailure n m
  angle : AngleRestriction n
  bound : n.Prime → ¬IsSquare (n : ZMod 13) → m ≤ 9
  prime : n.Prime → PrimeRestriction n m
  slices : MissingSlices n
  three : n%8=7 → ∀ (r s : ℤ) (H : ℕ), (n:ℤ)=6*s^2-r^2 → (H:ℤ)=Triple.aux r s →
      ∃ q : ℕ, q.Prime ∧ (q=3 ∨ q%12=11) ∧ q ∣ H ∧ q^2 ≤ H ∧
        ¬ Even (padicValNat q H) ∧ (q=3 ↔ (3:ℤ) ∣ s)
  eleven : n%8=7 → ∀ (r s : ℤ) (H : ℕ), (n:ℤ)=r^2+6*s^2 → (H:ℤ)=Core.aux r s →
    Core.Obstructed H ∨
      (∃ M l : ℤ, M^2+11*l^2=4*Core.aux r s ∧ (11:ℤ) ∣ M-2*(2*r+s)) ∧
      ∀ M l : ℤ, M^2+11*l^2=4*Core.aux r s → (11:ℤ) ∣ M-2*(2*r+s) →
        121*l^2 < (M+Core.offset r s)^2
  thirtyFive : n%8=7 → (n:ZMod 5)=1 ∨ (n:ZMod 5)=4 → ∀ (r s : ℤ) (H : ℕ),
    (n:ℤ)=6*s^2-r^2 → (H:ℤ)=Aux35.aux r s → (r:ZMod 7)≠0 → IsSquare (r:ZMod 7) →
    0<7*s+r → 0 ≤ r*(5*r-6*s) ∨ 29 ∣ H → Aux35.Blocked H

lemma barriers {n m : ℕ} (h : MinimalFailure n m) (ha : AngleRestriction n)
    (hb : n.Prime → ¬IsSquare (n : ZMod 13) → m ≤ 9) : Barriers n m :=
  ⟨h,ha,hb,primeRestrictionOfFailure h,missingOfFailure h.failure,
   fun h₈ _ _ _ he hh => Triple.obstruction h.residual.sf he h₈ hh h.failure,
   fun h₈ _ _ _ he hh => Core.restriction he h₈ hh h.failure,
   fun h₈ h₅ _ _ _ he hh hr hqr hu hl =>
     Aux35.obstruction h.residual.sf he h₅ h₈ hh hr hqr hu hl h.failure⟩

def normSearch (n : ℕ) (b : Bool) (r s : ℤ) :=
  if n.Prime then Blade.RegularSearch n b r s else Blade.Complements n b r s

def PositiveGoal := ∀ n m : ℕ, Barriers n m → ∀ r s : ℤ,
  (n:ℤ)=r^2+6*s^2 → normSearch n true r s

def NegativeGoal := ∀ n m : ℕ, Barriers n m → ¬Primary.Positive n → ∀ r s : ℤ,
  0≤r → 0<s → r≤2*s → (n:ℤ)=6*s^2-r^2 → normSearch n false r s

def OtherGoal := ∀ n m : ℕ, Barriers n m → ¬n.Prime →
  ¬Primary.Positive n → ¬Primary.Negative n →
  (n%8=7 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧
    ¬IsSquare (-6:ZMod p) ∧ ¬IsSquare (6:ZMod q)) →
  ∃ j p, Path.Grow 1 j p ∧ p.N=n ∧ 6^j ≤ 5^j*n

theorem branchReduction (h₁ : PositiveGoal) (h₂ : NegativeGoal) (h₃ : OtherGoal) :
    ∀ n : ℕ, Good n := by
  apply remainingCase
  intro n m hm ha hb _
  have h := barriers hm ha hb
  have hl := hm.large
  apply familyOfGood
  by_cases hp : Primary.Positive n
  · obtain ⟨r,s,he⟩ := hp
    have ht := h₁ n m h r s he
    rw [normSearch] at ht
    split at ht
    · rename_i hn
      exact (Blade.primePlus hn (by omega) he).mpr ht
    exact (Blade.positive (by omega) he).mpr ht
  by_cases hn : Primary.Negative n
  · obtain ⟨r,s,hr,hs,hl',he⟩ := hn
    have ht := h₂ n m h hp r s hr hs hl' he
    have hsq : r^2 ≤ 4*s^2 := by nlinarith
    rw [normSearch] at ht
    split at ht
    · rename_i hn'
      exact (Blade.primeMinus hn' (by omega) he hsq).mpr ht
    exact (Blade.negative (by omega) he hsq).mpr ht
  have hc : ¬n.Prime := by
    intro hn'
    rcases (h.prime hn').2.2 with h'|h'
    · exact hp h'.2.1
    obtain ⟨r,s,hr,hs,hl',he,_⟩ := h'.2
    exact hn ⟨r,s,hr,hs,hl',he⟩
  exact (Path.fastIff hm.residual.sf).mpr
    (h₃ n m h hc hp hn (fun h₈ => Primary.inertPair hm.residual.sf h₈ hp hn))

end FourSquareRefinement
#print axioms FourSquareRefinement.branchReduction
