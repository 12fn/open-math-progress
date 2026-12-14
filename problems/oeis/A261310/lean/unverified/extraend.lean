open OMA.S_oeis_a261310

namespace ZeroSpacing

def N₁ := 742332495423919902704642352015633246963354820539561764557271422

theorem tail_zero : a N₁ = 0 := by
  have hl {t v : ℕ} (h : Verify.Prefix t v) (hp : (10*(t+v)+9).Prime) :
      a (t+v) = 0 := by
    have hc : Verify.Clear t v v := by
      apply Verify.factored t v v [10*(t+v)+9] ⟨hp, trivial⟩
      simp [Nat.mod_eq_of_lt (show v < 10*(t+v)+9 by omega)]
    exact (Verify.skip h hc le_rfl).val.trans (Nat.sub_self v)
  rw [show N₁ = 67484772311265445700422032001421204269395892776323796806495488 + 674847723112654457004220320014212042693958927763237967750775934 by decide +kernel]
  exact hl (t := 67484772311265445700422032001421204269395892776323796806495488) (v := 674847723112654457004220320014212042693958927763237967750775934) Verify.s1804 Verify.p7423324954239199027046423520156332469633548205395617645572714229


theorem tail_necessary {n : ℕ} (hn : 1 ≤ n) (hz : a n = 0) (hbad : ¬ (X n).Prime) :
    ∃ b, N₁ ≤ b ∧ Cycle b n ∧ 316 ≤ K b n ∧
      24871879962183529836850220900322 ≤ 2^G b n * (12*K b n+21) ∧
      (1000000000 < K b n ∨ 71 ≤ G b n) ∧
      (G b n = 0 → 12435939981091764918425110450161 ≤ K b n) := by
  have hbig : N₁ < n := by
    by_contra! h
    exact hbad (Verify.full_prefix n hn h hz)
  let b := Nat.findGreatest (fun i => a i = 0) (n-1)
  have hle : b ≤ n-1 := Nat.findGreatest_le _
  have hl : N₁ ≤ n-1 := by omega
  have hb : N₁ ≤ b := Nat.le_findGreatest hl tail_zero
  have hpos : 1 ≤ N₁ := by decide +kernel
  have h : Cycle b n := by
    refine ⟨by omega, Nat.findGreatest_spec (P := fun i => a i = 0) hl tail_zero, by omega, ?_, hz⟩
    intro i hbi hin
    exact Nat.findGreatest_is_greatest (P := fun i => a i = 0) hbi (by omega)
  have hp : 7423324954239199027046423520156332469633548205395617645572714229 ≤ X b := by
    unfold X
    unfold N₁ at hb
    omega
  have hw := Cycle.scale_tail hp
  have hB : 0 < B b := Nat.le_sqrt.mpr (by omega)
  obtain ⟨h1,h2⟩ := h.oversized hbad
  have hu := Nat.le_of_mul_le_mul_right (hw.trans h1) hB
  refine ⟨b, hb, h, h.tail_count hp hbad, hu, ?_, ?_⟩
  · by_contra! hsmall
    have hh := Nat.mul_le_mul
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show G b n ≤ 70 by omega))
      (show 12*K b n+21 ≤ 12*1000000000+21 by omega)
    exact (by decide +kernel : ¬ 24871879962183529836850220900322 ≤ 2^70*(12*1000000000+21)) (hu.trans hh)
  · intro hg
    have := Nat.le_of_mul_le_mul_right (hw.trans (h2 hg)) hB
    omega

theorem prime_of_tail_bound {b n : ℕ} (h : Cycle b n) (hk : K b n ≤ 315) :
    (10*n+9).Prime := by
  by_contra hbad
  obtain ⟨c, _, h', hc, _⟩ := tail_necessary (h.pos.trans h.lt.le) h.stop hbad
  rcases lt_trichotomy c b with hlt | rfl | hgt
  · exact h'.mid b hlt h.lt h.start
  · omega
  · exact h.mid c hgt h'.lt h'.start

end ZeroSpacing
