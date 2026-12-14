lemma smallGood (n : ℕ) (hn : n ≤ 200000) : Good n := by
  obtain ⟨a,b,rfl,ha⟩ := Nat.sq_mul_squarefree n
  by_cases hb : b=0
  · subst b
    exact ofInt 0 0 0 0 0 (by simp) (by simp) (by simp)
  have hle : a ≤ 200000 :=
    (Nat.le_mul_of_pos_left a (show 0 < b^2 by positivity)).trans hn
  apply scale
  by_contra hf
  have hr := residualOfFailure ha hf
  exact hf (filtered a (Nat.zero_le _) (by omega) (passesOf hle ha hr.negOne hr.negTwo))

lemma multiplierBound {n m : ℕ} (hn : 1 < n) (hm : LeastMultiplier n m) : 4*m < 3*n :=
  leastRatio smallGood hn hm

def AngleRestriction (n : ℕ) :=
  (n.Prime → ¬IsSquare (n : ZMod 13) → Sector26 n) ∧
    (IsSquare (-26 : ZMod n) → (n:ZMod 8)=5 ∨ (n:ZMod 8)=7 → Sector26 n)

lemma angleOfFailure {n : ℕ} (h : Residual n) (hn : 0 < n) (hf : ¬ Good n) :
    AngleRestriction n := by
  refine ⟨fun hp => ?_,fun hq hr => sectorOfFailure (ofRoot26 hn hq hr) hf⟩
  have hh := h.prime_case hp
  exact fun hq => primeSector hp (by omega) hq hf

lemma remainingCase (h : ∀ n m : ℕ, MinimalFailure n m → AngleRestriction n →
    (n.Prime → ¬IsSquare (n : ZMod 13) → m ≤ 9) → ¬ShortVector n → BinaryFamily n)
    (n : ℕ) : Good n := by
  by_contra hn
  obtain ⟨k,m,hk⟩ := minimalFailure smallGood ⟨n,hn⟩
  have ha := angleOfFailure hk.residual (by have := hk.large; omega) hk.failure
  apply hk.failure
  refine ofFamily (h k m hk ha ?_ (mt ofShortVector hk.failure))
  intro hp h₁₃
  have hr := hk.residual.prime_case hp
  exact primeBound26 hp (by omega) h₁₃ hk.least hk.failure
