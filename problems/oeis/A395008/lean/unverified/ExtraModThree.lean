namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem five_odd_prime_narrow {p : ℕ} (hp : p.Prime) (h2 : p≠2) : Narrow (5*p^2) := by
  by_cases hs : 5*p^2 ≤ 1258
  · have hpu : p ≤ 15 := by nlinarith
    interval_cases p <;> norm_num at hp <;> try omega
    all_goals exact small_narrow (by decide) (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := QuaternionBalance.exceptional_core_prime_lift 5
      (by simp [QuaternionBalance.smallCores]) p hp h2 (by omega)
    exact ⟨x,y,z,⟨hzy,hyx,he⟩,hw⟩

theorem five_odd_square_narrow {y : ℕ} (hy : 1 < y) (hodd : ¬2 ∣ y) : Narrow (5*y^2) := by
  obtain ⟨p,hp,hpy⟩ := Nat.exists_prime_and_dvd (by omega : y≠1)
  have h2 : p≠2 := by rintro rfl; exact hodd hpy
  obtain ⟨q,rfl⟩ := hpy
  convert narrow_mul_square (five_odd_prime_narrow hp h2) q using 1 <;> ring

theorem not_record_mod_three_two {n : ℕ} (hg : 445 < n) (hn : n%3=2)
    (h4 : ¬4 ∣ n) : n ∉ recordsThrough n := by
  by_cases hex : ∀ y : ℕ, n≠5*y^2
  · exact not_record_mod_three (by omega) hn hex
  push Not at hex
  obtain ⟨y,he⟩ := hex
  have hy : 1 < y := by nlinarith
  have hodd : ¬2 ∣ y := by
    rintro ⟨q,rfl⟩
    apply h4
    refine ⟨5*q^2,?_⟩
    rw [he]
    ring
  apply not_record_of_narrow hg
  rw [he]
  exact five_odd_square_narrow hy hodd



theorem no_record_mod_three_two (n : ℕ) (hn : n%3=2) : n ∉ recordsThrough n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 445
    · intro hr
      have hm := (initial_record_set n hsmall).mp hr
      simp at hm
      omega
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h4
      intro hr
      have hm : 0 < m := by omega
      have hmod : m%3=2 := by omega
      exact ih m (by omega) hmod (record_four_imp_record m hm hr)
    · exact not_record_mod_three_two (by omega) hn h4

end ThreeSquareSpread
