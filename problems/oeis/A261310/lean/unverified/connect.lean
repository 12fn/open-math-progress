open OMA.S_oeis_a261310

namespace ZeroSpacing

def N₀ := 6851431864442163991985495448673029034

theorem last_zero : a N₀ = 0 := by
  have hl {t v : ℕ} (h : Verify.Prefix t v) (hp : (10*(t+v)+9).Prime) :
      a (t+v) = 0 := by
    have hc : Verify.Clear t v v := by
      apply Verify.factored t v v [10*(t+v)+9] ⟨hp, trivial⟩
      simp [Nat.mod_eq_of_lt (show v < 10*(t+v)+9 by omega)]
    exact (Verify.skip h hc le_rfl).val.trans (Nat.sub_self v)
  rw [show N₀ = 622857442222014908362317768062028091 + 6228574422220149083623177680611000943 by decide +kernel]
  exact hl (t := 622857442222014908362317768062028091) (v := 6228574422220149083623177680611000943) Verify.s599 Verify.p68514318644421639919854954486730290349

theorem necessary {n : ℕ} (hn : 1 ≤ n) (hz : a n = 0) (hbad : ¬ (X n).Prime) :
    ∃ b, N₀ ≤ b ∧ Cycle b n ∧ 142 ≤ K b n ∧
      13*(n-(b+1)) + 2 + r (X n) ≤ 7*X b + 6*(X n).sqrt ∧
      n-(b+1) ≤ (K b n+1)*B b ∧
      X b < (12*(K b n+1)+1)^(20*((K b n).sqrt+1)+4) ∧
      (1000000000 < K b n ∨ 28 ≤ G b n) ∧
      (G b n = 0 → 1200000000000000000 ≤ K b n) ∧
      X b < 11532 * (K b n + 1)^2 * (12*(G b n+1)+1)^(20*((G b n).sqrt+1)) ∧
      (∀ m, 0 < m → Nat.Coprime m 10 → (∀ t, b < t → t < n → g t ∣ m) →
        9*X b < 20*m) := by
  have hbig : N₀ < n := by
    by_contra! h
    exact hbad (Verify.checked_prefix n hn h hz)
  let b := Nat.findGreatest (fun i => a i = 0) (n-1)
  have hle : b ≤ n-1 := Nat.findGreatest_le _
  have hl : N₀ ≤ n-1 := by omega
  have hb : N₀ ≤ b := Nat.le_findGreatest hl last_zero
  have hpos : 1 ≤ N₀ := by decide +kernel
  have h : Cycle b n := by
    refine ⟨by omega, Nat.findGreatest_spec (P := fun i => a i = 0) hl last_zero, by omega, ?_, hz⟩
    intro i hbi hin
    exact Nat.findGreatest_is_greatest (P := fun i => a i = 0) hbi (by omega)
  have hp : 68514318644421639919854954486730290349 ≤ X b := by
    unfold X
    unfold N₀ at hb
    omega
  exact ⟨b, hb, h, h.at_least_142 hp hbad,
    small_gap h.pos h.start h.lt h.mid h.stop hbad, h.time_bound hbad, h.jump_lower hbad,
    (h.dichotomy hp hbad).1, (h.dichotomy hp hbad).2, h.combined_bound hbad,
    fun _ hm hc hd => h.large_multiple hm hc hd (by omega) hbad⟩

theorem prime_of_few_jumps {b n : ℕ} (h : Cycle b n) (hk : K b n ≤ 141) :
    (10*n+9).Prime := by
  by_contra hbad
  obtain ⟨c, _, h', hc, _⟩ := necessary (h.pos.trans h.lt.le) h.stop hbad
  rcases lt_trichotomy c b with hlt | rfl | hgt
  · exact h'.mid b hlt h.lt h.start
  · omega
  · exact h.mid c hgt h'.lt h'.start

end ZeroSpacing
