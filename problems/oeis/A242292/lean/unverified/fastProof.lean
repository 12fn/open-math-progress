theorem fastLeaf_false {g m n : ℕ} (hgm : g ∣ m)
    (h : g^n % m = 0) : fastLeaf m g n = false := by
  have hnot : g < m → Nat.gcd (m/g) g ≠ 1 := by
    intro hlt hcop
    have hc : (m/g).Coprime g := hcop
    have hdv : m/g ∣ g^n := (Nat.div_dvd_of_dvd hgm).trans (Nat.dvd_of_mod_eq_zero h)
    have h1 := (hc.pow_right n).eq_one_of_dvd hdv
    have he := Nat.mul_div_cancel' hgm
    rw [h1, mul_one] at he
    exact hlt.ne he
  simpa [fastLeaf,h] using hnot

theorem fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) :
    sweep s d w = true := by
  induction d generalizing s w with
  | zero =>
    simp only [fastSweep, sweep, Bool.or_eq_true] at h ⊢
    rcases h with h|h
    · exact Or.inl h
    right
    by_contra! he
    simp only [bne_iff_ne, ne_eq, not_not] at he
    rw [fastLeaf_false (Nat.gcd_dvd_right _ _) he] at h
    contradiction
  | succ d ih =>
    rw [fastSweep] at h
    rw [sweep]
    exact Bool.and_eq_true_iff.mpr ⟨ih (Bool.and_eq_true_iff.mp h).1,
      ih (Bool.and_eq_true_iff.mp h).2⟩
