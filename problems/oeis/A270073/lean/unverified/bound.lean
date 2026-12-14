lemma leastRatio (hsmall : ∀ n : ℕ, n ≤ 200000 → Good n) {n m : ℕ} (hn : 1 < n)
    (hm : LeastMultiplier n m) : 4*m < 3*n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hh : 0 < n := by omega
  have hp' := hp.two_le
  by_cases hg : Good p
  · exact boundLift hh hm hd (r := 1) (by decide) (by omega) (by simpa)
  have hl : 200000 < p := lt_of_not_ge (mt (hsmall p) hg)
  have hr : p%40=31 ∨ p%40=39 := by
    by_contra! hf
    exact hg (goodPrime hp hf.1 hf.2)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,c,r,_,_,_,_,_,_,hr₁,hr₂,he⟩ := Fractions.properMultiple (by omega : p%4=3) hl
  refine boundLift hh hm hd hr₁ hr₂ ?_
  refine ofInt ((a:ℤ)^2) ((b:ℤ)^2) c 0 (a*b) (by positivity) ?_ (by ring)
  rw [← he]
  push_cast
  ring

structure MinimalFailure (n m : ℕ) : Prop where
  large : 200000 < n
  residual : Residual n
  lower : ∀ k : ℕ, k<n → Good k
  failure : ¬ Good n
  least : LeastMultiplier n m
  nontrivial : 1 < m
  small : 4*m < 3*n
  first : m ≤ n.minFac
  coprime : n.Coprime m ∨ (m = n.minFac ∧ m^2 ≤ n)

lemma minimalFailure (hsmall : ∀ n : ℕ, n ≤ 200000 → Good n)
    (hf : ∃ n, ¬ Good n) : ∃ n m, MinimalFailure n m := by
  classical
  let n := Nat.find hf
  have hn : ¬ Good n := Nat.find_spec hf
  have hl : ∀ k : ℕ, k<n → Good k := fun k h => not_not.mp (Nat.find_min hf h)
  have hlarge : 200000 < n := lt_of_not_ge (mt (hsmall n) hn)
  have h₁ : 1 < n := by omega
  have hs : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    obtain ⟨k,hk⟩ := hd
    have hp' : 1 < p*p := by have := hp.two_le; nlinarith
    have hk' : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*p*k by omega)
    have hk'' : k < n := by nlinarith
    apply hn
    rw [hk,← sq]
    exact scale p (hl k hk'')
  obtain ⟨m,hm⟩ := leastExists (show 0 < n by omega)
  have hb := leastBound h₁ hm hl
  have he := leastRatio hsmall h₁ hm
  refine ⟨n,m,hlarge,residualOfFailure hs hn,hl,hn,hm,?_,he,hb,?_⟩
  · by_contra! hc
    have hm' : m=1 := by have := hm.positive; omega
    exact hn (by simpa [hm'] using hm.rep)
  rcases hb.eq_or_lt with heq|hlt
  · refine .inr ⟨heq,?_⟩
    rw [heq]
    apply Nat.minFac_sq_le_self (by omega)
    intro hp
    have hh := hp.minFac_eq
    omega
  exact .inl (coprimeOfSmall hm.positive hlt)
