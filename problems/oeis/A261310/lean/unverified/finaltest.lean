
theorem obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬ (X n).Prime) :
    ∃ b n, N₁ ≤ b ∧ Cycle b n ∧ (X b).Prime ∧ ¬ (X n).Prime ∧
      316 ≤ K b n ∧ (1000000000 < K b n ∨ 151 ≤ G b n) ∧
      History (X b) (X n) 0 (K b n) ∧ Touches (X n) 0 ∧
      X b < 12*(65536^(10*((G b n).sqrt+1))*(12*K b n+31))^2 := by
  classical
  let n := Nat.find hb
  obtain ⟨hn,hz,hc⟩ := Nat.find_spec hb
  obtain ⟨b,hl,h,hk,_⟩ := tail_necessary hn hz hc
  have hprime : (X b).Prime := by
    by_contra hbad
    exact Nat.find_min hb h.lt ⟨h.pos,h.start,hbad⟩
  have hbig : 20000 ≤ X b := by unfold N₁ at hl; unfold X; omega
  have he := h.complete_history
  refine ⟨b,n,hl,h,hprime,hc,by omega,?_,he,he.touches hbig hc,h.fixed_bound hc⟩
  by_cases hh : 1000000000 < K b n
  · exact .inl hh
  · have ht := h.tail_many hc (by unfold N₁ at hl; unfold X; omega) (not_lt.mp hh)
    exact .inr ht

theorem of_no_crossing
    (h : ∀ n, N₁ < n → ¬ (X n).Prime → ¬ Touches (X n) 0) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,m,hl,hh,_,hbad,_,_,_,ht,_⟩ := obstruction ⟨n,hn,hz,hc⟩
  exact h m (hl.trans_lt hh.lt) hbad ht

theorem of_growth_bounds
    (h : ∀ b n, N₁ ≤ b → Cycle b n → (X b).Prime →
      (K b n)^4 ≤ X b ∧ (5*G b n ≤ Nat.log 2 (X b) ∨
        640000*G b n ≤ (Nat.log 2 (X b))^2)) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,m,hl,hh,hp,hbad,_⟩ := obstruction ⟨n,hn,hz,hc⟩
  obtain ⟨h1,h2⟩ := h b m hl hh hp
  refine hbad (hh.prime_by_growth ?_ h1 h2)
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp.ne_zero).mpr
  rw [show (2:ℕ)^180 = 1532495540865888858358347027150309183618739122183602176 by decide +kernel]
  unfold N₁ at hl
  unfold X
  omega
