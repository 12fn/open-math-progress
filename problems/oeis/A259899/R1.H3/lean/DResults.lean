import Small
import DF
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real
namespace HeightSwitch.Wide
open Threshold

theorem through_1000 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊Real.sqrt (K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  refine ⟨K,_,hk,hm,hs,fun n hn hu => (Local.pass_iff hn _).mpr ?_⟩
  have he : (10:ℕ)^1000 = (10^200)^5 := by rw [← pow_mul]
  exact (Lattice.certified_1000 hk hm n hn (hu.trans_eq he)).2

theorem through_4096 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^4096 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊√(K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  refine ⟨K,_,hk,hm,hs,fun n hn hu => (Local.pass_iff hn _).mpr ?_⟩
  have he : (10:ℕ)^4096 = (10^128)^32 := by rw [← pow_mul]
  exact (Lattice.certified_4096 hk hm n hn (hu.trans_eq he)).2

lemma power_limit : 18*10^2047 < Lattice.limit := by
  rw [show 18*10^2047 = 18*(10^204)^10*10^7 by rw [← pow_mul,mul_assoc 18,← pow_add]]
  exact Lattice.deep

set_option exponentiation.threshold 2100 in
theorem integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^2047 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h) := by
  rw [Local.exact_gap hk hm]
  have hl : 18*10^99 ≤ (18:ℕ)*10^2047 :=
    Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) (by decide))
  constructor
  · exact fun ht h hh => ht h (hl.trans_lt hh)
  · intro ht h hh
    by_cases hu : 18*10^2047 < h+2
    · exact ht h hu
    have hg := Lattice.grid_prefix hk hm h (by omega) ((le_of_not_gt hu).trans_lt power_limit)
    have he := edge_bounds.1.trans_le hg
    exact ⟨by linarith only [he,width_cutoff],fun hf => (hf.not_ge he.le).elim⟩

end HeightSwitch.Wide
