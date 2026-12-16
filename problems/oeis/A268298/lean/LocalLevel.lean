import LocalBound
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_square_card {R : ℕ} {S : Finset ℕ}
    (hc : ∀ n ∈ S, n ≤ R^48 ∧ squareOrTriple n) :
    (S.card:ℝ) ≤ 2*((R:ℝ)^24+1) := by
  let I := range (R^24+1)
  have h : S ⊆ I.image (fun m => m^2) ∪ I.image (fun m => 3*m^2) := by
    intro n hn
    obtain ⟨hu,m,hm⟩ := hc n hn
    have hl : m^2 ≤ R^48 := by omega
    have hi : m ∈ I := mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by rw [← pow_mul];exact hl)))
    rcases hm with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨m,hi,h.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨m,hi,h.symm⟩)
  have hh := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [← two_mul,show I.card=R^24+1 from card_range _] at hh
  exact_mod_cast hh

lemma local_level {n R : ℕ} (hr : 2 ≤ R) (hR : localLog R < (R:ℝ)^12) (hu : 3*n ≤ R^48)
    (he : a n=1) : localCases R (localLog R) n ∨ squareOrTriple n := by
  by_cases hn : n=0
  · exact .inr ⟨0,.inl (by simp [hn])⟩
  obtain ⟨k,M,h3,hnM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by decide)
  by_cases hs : IsSquare M
  · rw [hnM]
    exact .inr (square_or_triple k hs)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (fun hx => h3 (by rw [hx];simp))
  have hM1 : M≠1 := fun h => hs (by rw [h];exact ⟨1,rfl⟩)
  have h := tri_needed (k:=k) (by omega : 1<M) h3 (by rwa [← hnM]) hs
  rw [← hnM] at h
  obtain ⟨i,j,hm,ht⟩ := h
  have hl := localLog_bound (by omega : 0<R)
  refine .inl (local_route hr (by omega) hu (by linarith) hR ?_ hm ht)
  have h1 : (↑(3*n):ℝ) ≤ (R:ℝ)^48 := by exact_mod_cast hu
  have h2 := Real.log_le_log (by positivity : (0:ℝ) < 2*↑(3*n:ℕ))
    (by linarith [show (0:ℝ) ≤ R^48 by positivity] : 2*↑(3*n:ℕ) ≤ 18*(R:ℝ)^48)
  unfold localLog
  linarith

open Classical in
theorem level_three_quarters {N R : ℕ} (hr : 2 ≤ R) (hn : 3*N ≤ R^48) :
    (↑(#{n ∈ range N | a n = 1}):ℝ) ≤
      800000004*(R:ℝ)^36*(16+4*Real.log (18*(R:ℝ)^48))^6 := by
  let S := (range N).filter (fun n => a n = 1)
  let L := localLog R
  change (S.card:ℝ) ≤ 800000004*(R:ℝ)^36*L^6
  have hl : 16 ≤ L := localLog_bound (by omega)
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1≤R by omega)
  have hl' : 1 ≤ L := by linarith
  have hu (n : ℕ) (hn' : n ∈ S) : 3*n ≤ R^48 := by
    have := mem_range.mp (mem_filter.mp hn').1
    omega
  by_cases h : L < (R:ℝ)^12
  · have hc (n : ℕ) (hn' : n ∈ S) : localCases R L n ∨ (n ≤ R^48 ∧ squareOrTriple n) := by
      have h1 := hu n hn'
      exact (local_level hr h h1 (mem_filter.mp hn').2).imp_right (fun h => ⟨by omega,h⟩)
    apply (count_split _ _ hc (fun _ h => local_estimate (by omega) h)
      (fun _ h => local_square_card h)).trans
    have h1 := pow_le_pow_right₀ hr1 (by decide : 24 ≤ 36)
    have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ (R:ℝ)^36) (one_le_pow₀ hl' (n:=6))
    change 800000000*(R:ℝ)^36*L^6 + 2*((R:ℝ)^24+1) ≤ _
    linarith [one_le_pow₀ hr1 (n:=36)]
  have hs : S.card ≤ N := (card_le_card (filter_subset _ _)).trans (card_range _).le
  have h0 : (S.card:ℝ) ≤ (R:ℝ)^48 := by exact_mod_cast (show S.card ≤ R^48 by omega)
  apply h0.trans
  rw [show (48:ℕ)=36+12 by decide,pow_add]
  exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num))
    ((le_of_not_gt h).trans (le_self_pow₀ hl' (by decide))) (by positivity) (by positivity)

