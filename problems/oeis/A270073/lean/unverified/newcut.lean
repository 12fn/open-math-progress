def PrimeRestriction (p m : ℕ) : Prop :=
  ((¬IsSquare (p : ZMod 13) ∨ ¬IsSquare (p : ZMod 17)) → m=2) ∧
  (∃ r : ℕ, 0 < r ∧ r < p ∧ ZeroCross (p*r)) ∧
  ((p%24=7 ∧ (∃ u v : ℤ, (p:ℤ)=u^2+6*v^2) ∧
    ∃ x y q : ℕ, p=x^2+x*y+y^2 ∧ q.Prime ∧ q%4=3 ∧ q^2 ≤ p ∧ q ∣ x*y ∧
      ¬Even (padicValNat q (x*y)) ∧ ¬IsSquare (q:ZMod p)) ∨
   (p%24=23 ∧ ∃ r s : ℤ, 0 ≤ r ∧ 0 < s ∧ r ≤ 2*s ∧ (p:ℤ)=6*s^2-r^2 ∧
      ∀ H : ℕ, (H:ℤ)=16*s^2-5*r^2 → 3*s^2 ≤ r^2 → ¬IsSquare (-2 : ZMod H)))

lemma primeRestrictionOfFailure {p m : ℕ} (hm : MinimalFailure p m) (hp : p.Prime) :
    PrimeRestriction p m := by
  have hr := hm.residual.prime_case hp
  have h₈ : p%8=7 := by omega
  refine ⟨?_,primeZeroMultiple hp h₈ hm.large,?_⟩
  · intro h
    have ht := hm.least.least 2 (by decide) (ofZeroCross (doublePrime hp hr h))
    have hl := hm.nontrivial
    omega
  have hd : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  rcases (show p%24=7 ∨ p%24=23 by omega) with h|h
  · exact .inl ⟨h,Pell.positivePrimary hp h,eisensteinObstruction hp h hm.failure⟩
  obtain ⟨r,s,hr,hs,hb,hp'⟩ := Pell.negativePrimary hp h
  exact .inr ⟨h,r,s,hr,hs,hb,hp',fun _ he hs' hh =>
    hm.failure (ofMinusNormRoot h₈ hp' he hs' hh)⟩

def MissingSlices (n : ℕ) :=
  ¬ShortVector n ∧ ¬EisensteinSlice n ∧ ¬SixSlice n ∧ ¬NegativeSixSlice n

lemma missingOfFailure {n : ℕ} (hn : ¬ Good n) : MissingSlices n :=
  ⟨mt ofShortVector hn,mt ofEisenstein hn,mt ofSixSlice hn,mt ofNegativeSixSlice hn⟩
