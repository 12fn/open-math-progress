import OMAStatements.S_oeis_a234429

namespace A234429

lemma fixed_factor (u k : ℕ) (hu : 0<u) (hk : 0<k) (h : (10*u-1).totient ∣ k) :
    ¬(u*10^(k+1)-1).Prime := by
  let d := 10*u-1
  have hd : 1<d := by dsimp [d]; omega
  have ht : Nat.Coprime 10 d := by
    change Nat.gcd 10 d = 1
    rw [Nat.gcd_rec,show d%10=9 by dsimp [d]; omega]
    decide
  obtain ⟨l,hl⟩ := h
  have he : 10^k ≡ 1 [MOD d] := by
    rw [hl]
    change 10^(d.totient*l) ≡ 1 [MOD d]
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient ht).pow l
  have he' : d ∣ 10^k-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ 10^k)).mp he.symm
  have hpow := pow_pos (by decide : 0<10) k
  have hu' : 0<u*10^(k+1) := by positivity
  have hsum : u*10^(k+1)-1 = (10*u)*(10^k-1)+d := by
    dsimp [d]
    zify [show 1 ≤ 10^k by omega,show 1≤10*u by omega, show 1 ≤ u*10^(k+1) by omega]
    ring
  have hdvd : d ∣ u*10^(k+1)-1 := by rw [hsum]; exact dvd_add (dvd_mul_of_dvd_right he' _) dvd_rfl
  have hlarge : d < u*10^(k+1)-1 := by
    rw [hsum]
    have h10 : 1 < 10^k := lt_of_lt_of_le (by decide : 1<10) (Nat.pow_le_pow_right (n := 10) (by decide) (show 1 ≤ k by omega))
    have hpos : 0 < (10*u)*(10^k-1) := Nat.mul_pos (by omega) (by omega)
    omega
  intro hp
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

theorem finite_templates_miss (U : Finset ℕ) (hu : ∀ u∈U, 0<u) :
    ∃ M : ℕ, 0<M ∧ ∀ t : ℕ, 0<t → ∀ u∈U, ¬(u*10^(M*t+1)-1).Prime := by
  let M := ∏ u∈U, (10*u-1).totient
  have hM : 0<M := Finset.prod_pos fun u h =>
    Nat.totient_pos.mpr (by have := hu u h; omega)
  refine ⟨M,hM,?_⟩
  intro t ht u hU
  have hd : (10*u-1).totient ∣ M := Finset.dvd_prod_of_mem _ hU
  exact fixed_factor u (M*t) (hu u hU) (Nat.mul_pos hM ht) (dvd_mul_of_dvd_left hd t)

end A234429
