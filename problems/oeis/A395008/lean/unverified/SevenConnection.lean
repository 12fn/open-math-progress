
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem width_bound_fortynine {n : ℕ} (hdiv : 49 ∣ n) : 2*(width n)^2 ≤ n := by
  cases hs : spread n with
  | none => simp [width,hs]
  | some s =>
    obtain ⟨x,y,z,hr,hw⟩ := (spread_attains n s).mp ⟨s,hs,le_rfl⟩
    apply width_bound_of_balanced
    apply ModThreeSpread.balanced_fortynine (by exact_mod_cast hdiv)
    refine ⟨x,y,z,?_⟩
    exact_mod_cast hr.2.2.symm

theorem not_record_fortynine {n : ℕ} (hg : 256 < n) (hdiv : 49 ∣ n) :
    n ∉ recordsThrough n := by
  obtain ⟨b,hb,hbn,hbound⟩ := half_lower_envelope n hg
  have hw := width_bound_fortynine hdiv
  intro hr
  have hlt := ((record_iff (by omega : 0<n)).mp hr).2 b hb hbn
  have hh := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
  omega

end ThreeSquareSpread
