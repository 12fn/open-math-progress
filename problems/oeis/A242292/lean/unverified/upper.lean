set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper_test : fastSweep 32769 15 (blockProd 1 15) = true := by decide +kernel

theorem checked_upper {n : ℕ} (hn : 32769 ≤ n) (hup : n ≤ 65536)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  refine sweep_sound hn (by omega : n < 32769+2^15) ?_ (fast_implies_sweep upper_test) h
  intro p k _ hk hks hd
  exact hd.trans (term_dvd_block hk (by omega))
#print axioms checked_upper
