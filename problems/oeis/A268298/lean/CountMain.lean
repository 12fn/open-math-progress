import CountLevel
open Finset OMA.S_oeis_a268298
namespace A268298


open Classical in
theorem level_four_fifths {N R : ℕ} (hr : 2 ≤ R) (hn : 3*N ≤ R^30) :
    (↑(#{n ∈ range N | a n = 1}):ℝ) ≤
      220004*(R:ℝ)^24*(16+4*Real.log (18*(R:ℝ)^30))^4 := by
  let S := (range N).filter (fun n => a n = 1)
  let L := triLog R
  change (S.card:ℝ) ≤ 220004*(R:ℝ)^24*L^4
  have hl : 16 ≤ L := triLog_bound (by omega)
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1≤R by omega)
  have hl' : 1 ≤ L := by linarith
  have hu (n : ℕ) (hn' : n ∈ S) : 3*n ≤ R^30 := by
    have := mem_range.mp (mem_filter.mp hn').1
    omega
  by_cases h : L < (R:ℝ)^6
  · have hc (n : ℕ) (hn' : n ∈ S) : triCases R L n ∨ (n ≤ R^30 ∧ squareOrTriple n) := by
      have h1 := hu n hn'
      exact (tri_level hr h h1 (mem_filter.mp hn').2).imp_right (fun h => ⟨by omega,h⟩)
    apply (count_split _ _ hc (fun _ h => tri_estimate (by omega) h)
      (fun _ h => square_triple_card h)).trans
    have h1 := pow_le_pow_right₀ hr1 (by decide : 15 ≤ 24)
    have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ (R:ℝ)^24) (one_le_pow₀ hl' (n:=4))
    change 220000*(R:ℝ)^24*L^4 + 2*((R:ℝ)^15+1) ≤ _
    linarith [one_le_pow₀ hr1 (n:=24)]
  have hs : S.card ≤ N := (card_le_card (filter_subset _ _)).trans (card_range _).le
  have h0 : (S.card:ℝ) ≤ (R:ℝ)^30 := by exact_mod_cast (show S.card ≤ R^30 by omega)
  apply h0.trans
  rw [show (30:ℕ)=24+6 by decide,pow_add]
  exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num))
    ((le_of_not_gt h).trans (le_self_pow₀ hl' (by decide))) (by positivity) (by positivity)

