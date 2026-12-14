
theorem prime_of_counts {b n : ℕ} (h : Cycle b n) (hk : K b n ≤ 1000000000)
    (hg : G b n < 151) : (10*n+9).Prime := by
  by_contra hbad
  obtain ⟨c, hlow, h', _⟩ := tail_necessary (h.pos.trans h.lt.le) h.stop hbad
  rcases lt_trichotomy c b with hlt | rfl | hgt
  · exact h'.mid b hlt h.lt h.start
  · exact (not_le_of_gt hg) (h.tail_many hbad (by unfold N₁ at hlow; unfold X; omega) hk)
  · exact h.mid c hgt h'.lt h'.start

