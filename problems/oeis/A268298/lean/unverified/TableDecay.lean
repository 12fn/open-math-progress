import TableEstimate
open Finset OMA.S_oeis_a268298
namespace A268298

lemma recip_mass_large (H : ℝ) : ∃ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p) ∧ H < recipMass S := by
  have h (n : ℕ) : ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ (n:ℝ) ≤ 2*recipMass S := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp [recipMass]⟩
    | succ n ih =>
      obtain ⟨S,hs,hn⟩ := ih
      let k := S.sup id + 1
      let T := (4 ^ (k.primesBelow.card+1)).succ.primesBelow \ k.primesBelow
      have ht : 1/2 ≤ recipMass T := one_half_le_sum_primes_ge_one_div k
      have ht' : ∀ p ∈ T, Nat.Prime p :=
        fun p hp => (Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1).2
      have hd : Disjoint S T := by
        apply disjoint_left.mpr
        intro p hp hp'
        have h1 : p ≤ S.sup id := le_sup (f:=id) hp
        exact (mem_sdiff.mp hp').2 (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le h1,hs p hp⟩)
      refine ⟨S ∪ T,fun p hp => (mem_union.mp hp).elim (hs p) (ht' p),?_⟩
      rw [show recipMass (S ∪ T)=recipMass S+recipMass T from sum_union hd,Nat.cast_succ]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*H)
  obtain ⟨S,hs,hl⟩ := h n
  exact ⟨S,hs,by linarith⟩

theorem tableDecay {ε : ℝ} (he : 0 < ε) : ∃ D : ℕ, 0 < D ∧
    ∀ B : ℕ, D ∣ B → ((tableEntries B).card:ℝ) ≤ ε * (B:ℝ)^2 := by
  obtain ⟨S,hs,hh⟩ := recip_mass_large (8/ε^2)
  refine ⟨tableMod S, tableMod_pos hs,?_⟩
  have h1 : (∏ p ∈ S, tableLoss p) ≤ ε^2 := by
    have h2 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hh
    have h3 : 0 ≤ ∏ p ∈ S, tableLoss p := prod_nonneg fun p hp => (tableLoss_est (hs p hp)).1
    have h4 : 0 < 1+recipMass S/8 := by linarith [show 0 ≤ 8/ε^2 by positivity]
    exact (mul_le_mul_iff_right₀ h4).mp ((tableLoss_prod hs).trans (by nlinarith))
  intro B hd
  have h2 := (tableEntries_prod hs hd).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  exact h2.trans_eq (by ring)
#print axioms tableDecay
