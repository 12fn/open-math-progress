
def extraW2 : ℕ :=
  let P := blockProd 73729 12
  (mergeRem P (mergeRem P (mergeRem P (mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)) (blockProd 57345 13)) (blockProd 65537 12)) (blockProd 69633 12))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extraC2 : fastSweep 73729 12 extraW2 = true := by decide +kernel

theorem block_73729_aux (hc : fastSweep 73729 12 extraW2 = true)
    {n : ℕ} (hn : 73729 ≤ n) (hu : n ≤ 77824)
    (h : ¬∃ p, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  have hhi : n < 73729+2^12 := by omega
  refine sweep_sound hn hhi ?_ (fast_implies_sweep hc) h
  intro p k hpn hk hks hd
  have hP := hpn.trans (term_dvd_block hn hhi)
  unfold extraW2
  dsimp only
  apply mergeRem_dvd hP
  by_cases h69633 : 69633 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h69633 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h65537 : 65537 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h65537 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h57345 : 57345 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h57345 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h49153 : 49153 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h49153 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h32769 : 32769 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h32769 (by omega)))
  left
  exact hd.trans (term_dvd_block hk (by omega))

theorem extend_77824
    (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 73728 → (¬∃ p, Prim x p) → x ∈ ({1,5,16} : Finset ℕ))
    (hc : fastSweep 73729 12 extraW2 = true)
    {x : ℕ} (hx : 0 < x) (hu : x ≤ 77824)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) := by
  by_cases hle : x ≤ 73728
  · exact hprev hx hle h
  · exact block_73729_aux hc (by omega) hu h

theorem prefix_77824 {x : ℕ} (hx : 0 < x) (hu : x ≤ 77824)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) :=
  extend_77824 (fun hx hu h => prefix_73728 hx hu h) extraC2 hx hu h
