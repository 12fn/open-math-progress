import Mathlib
theorem composite_class (K : ℕ) :
    ∃ a d T : ℕ, 0 < d ∧ a.Coprime d ∧
      ∀ n > T, n ≡ a [MOD d] → ∀ k, 1 ≤ k → k ≤ K → ¬(n*k-16).Prime := by
  induction K with
  | zero =>
    exact ⟨1,1,0, by decide, by decide, by intros; omega⟩
  | succ K ih =>
    obtain ⟨a, d, T, hd, ha, h⟩ := ih
    obtain ⟨r, hr, hpr⟩ := Nat.exists_infinite_primes (d+K+18)
    have co (s : ℕ) (hs : 0 < s) (hsr : s < r) : s.Coprime r :=
      (hpr.coprime_iff_not_dvd.mpr (fun he => hsr.not_ge (Nat.le_of_dvd hs he))).symm
    obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (co (K+1) (by omega) (by omega)) hpr.one_lt
    have hv' : (K+1)*v ≡ 1 [MOD r] := by
      change _ = 1 % r
      rwa [Nat.mod_eq_of_lt hpr.one_lt]
    obtain ⟨b, hba, hbv⟩ := Nat.chineseRemainder (co d hd (by omega)) a (16*v)
    have hb : b*(K+1) ≡ 16 [MOD r] := by
      apply (hbv.mul_right (K+1)).trans
      rw [Nat.mul_assoc, Nat.mul_comm v]
      simpa using hv'.mul_left 16
    have hbd : b.Coprime d := by
      have hg := (hba.dvd_iff (Nat.gcd_dvd_right b d)).mp (Nat.gcd_dvd_left b d)
      exact Nat.eq_one_of_dvd_one (ha.gcd_eq_one ▸ Nat.dvd_gcd hg (Nat.gcd_dvd_right b d))
    have hbr : b.Coprime r := by
      apply Nat.Coprime.symm
      apply hpr.coprime_iff_not_dvd.mpr
      intro hdiv
      have h16 := (hb.dvd_iff (dvd_refl r)).mp (dvd_mul_of_dvd_left hdiv (K+1))
      have := Nat.le_of_dvd (by decide : 0 < 16) h16
      omega
    refine ⟨b, d*r, T+r+16, Nat.mul_pos hd hpr.pos, hbd.mul_right hbr, ?_⟩
    intro n hn he k hk hK
    rcases hK.eq_or_lt with rfl | hlt
    · have he' := he.of_dvd (dvd_mul_left r d)
      have hm := (he'.mul_right (K+1)).trans hb
      have hle := Nat.le_mul_of_pos_right n (show 0 < K+1 by omega)
      have hdiv := (Nat.modEq_iff_dvd' (by omega : 16 ≤ n*(K+1))).mp hm.symm
      intro hp
      rcases hp.eq_one_or_self_of_dvd r hdiv with h1 | h1 <;> omega
    · exact h n (by omega) ((he.of_dvd (dvd_mul_right d r)).trans hba) k hk (by omega)

theorem no_fixed_list (K N : ℕ) :
    ∃ q > N, q.Prime ∧ ∀ k, 1 ≤ k → k ≤ K → ¬(q*k-16).Prime := by
  obtain ⟨a, d, T, hd, ha, h⟩ := composite_class K
  obtain ⟨q, hq, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq (T+N) hd.ne' ha
  exact ⟨q, by omega, hp, h q (by omega) he⟩
