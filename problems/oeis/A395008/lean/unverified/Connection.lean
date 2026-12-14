
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem width_bound_mod_three {n : ℕ} (hn : n%3=2)
    (hex : ∀ y : ℕ, n ≠ 5*y^2) : 2*(width n)^2 ≤ n := by
  cases hs : spread n with
  | none => simp [width,hs]
  | some s =>
    obtain ⟨x,y,z,hr,hw⟩ := (spread_attains n s).mp ⟨s,hs,le_rfl⟩
    obtain ⟨a,b,c,hcb,hba,he,hab⟩ := ModThreeSpread.balanced_nat hn
      ⟨x,y,z,hr.2.2.symm⟩ hex
    obtain ⟨w,hw,hwl⟩ := (spread_attains n (a-c)).mpr ⟨a,b,c,⟨hcb,hba,he.symm⟩,le_rfl⟩
    rw [hs] at hw
    cases hw
    have hh := Nat.pow_le_pow_left hwl 2
    simp only [width,hs,Option.getD_some]
    omega

theorem half_lower_envelope (n : ℕ) (hn : 256 < n) :
    ∃ b : ℕ, 0 < b ∧ b < n ∧ n ≤ 2*(width b)^2 := by
  have h256 : width 256=16 := by simpa using width_power_four 4
  have h445 : width 445=17 := by decide +kernel
  have h520 : width 520=18 := by
    change width (4*130)=18
    rw [width_four]
    have : width 130=9 := by decide +kernel
    omega
  have h592 : width 592=24 := by
    change width (4*148)=24
    rw [width_four]
    have : width 148=12 := by decide +kernel
    omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n ≤ 512
    · exact ⟨256,by omega,hn,by rw [h256]; omega⟩
    by_cases h2 : n ≤ 578
    · exact ⟨445,by omega,by omega,by rw [h445]; omega⟩
    by_cases h3 : n ≤ 648
    · exact ⟨520,by omega,by omega,by rw [h520]; omega⟩
    by_cases h4 : n ≤ 1024
    · exact ⟨592,by omega,by omega,by rw [h592]; omega⟩
    obtain ⟨b,hb,hbn,hw⟩ := ih ((n+3)/4) (by omega) (by omega)
    refine ⟨4*b,by omega,by omega,?_⟩
    rw [width_four]
    nlinarith [Nat.mod_lt (n+3) (by decide : 0<4),Nat.mod_add_div (n+3) 4]

theorem not_record_mod_three {n : ℕ} (hg : 256 < n) (hn : n%3=2)
    (hex : ∀ y : ℕ, n ≠ 5*y^2) : n ∉ recordsThrough n := by
  obtain ⟨b,hb,hbn,hbound⟩ := half_lower_envelope n hg
  have hw := width_bound_mod_three hn hex
  intro hr
  have hlt := ((record_iff (by omega : 0<n)).mp hr).2 b hb hbn
  have hh := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
  omega

theorem width_bound_nine {n : ℕ} (hdiv : 9 ∣ n) : 2*(width n)^2 ≤ n := by
  cases hs : spread n with
  | none => simp [width,hs]
  | some s =>
    obtain ⟨x,y,z,hr,hw⟩ := (spread_attains n s).mp ⟨s,hs,le_rfl⟩
    have hi : ∃ x y z : ℤ, x^2+y^2+z^2=(n:ℤ) := by
      refine ⟨x,y,z,?_⟩
      exact_mod_cast hr.2.2.symm
    have hd : (9:ℤ) ∣ (n:ℤ) := by exact_mod_cast hdiv
    obtain ⟨a,b,c,hc,hcb,hba,he,hab⟩ := ModThreeSpread.sorted_representation
      (ModThreeSpread.balanced_nine hd hi)
    lift c to ℕ using hc
    lift b to ℕ using (by omega : 0 ≤ b)
    lift a to ℕ using (by omega : 0 ≤ a)
    have hcb' : c ≤ b := by exact_mod_cast hcb
    have hba' : b ≤ a := by exact_mod_cast hba
    have he' : n=a^2+b^2+c^2 := by exact_mod_cast he.symm
    rw [← Int.natCast_sub (hcb'.trans hba')] at hab
    have hab' : 2*(a-c)^2 ≤ n := by exact_mod_cast hab
    obtain ⟨w,hw,hwl⟩ := (spread_attains n (a-c)).mpr ⟨a,b,c,⟨hcb',hba',he'⟩,le_rfl⟩
    rw [hs] at hw
    cases hw
    have hh := Nat.pow_le_pow_left hwl 2
    simp only [width,hs,Option.getD_some]
    omega

theorem not_record_nine {n : ℕ} (hg : 256 < n) (hdiv : 9 ∣ n) :
    n ∉ recordsThrough n := by
  obtain ⟨b,hb,hbn,hbound⟩ := half_lower_envelope n hg
  have hw := width_bound_nine hdiv
  intro hr
  have hlt := ((record_iff (by omega : 0<n)).mp hr).2 b hb hbn
  have hh := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
  omega

end ThreeSquareSpread
