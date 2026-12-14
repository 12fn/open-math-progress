
theorem seven_small {m : ℕ} (hm : m ≤ 65536) (h7 : m%8=7) : Good m := by
  have := all_blocks (m/8) (by omega) (by omega)
  rwa [show 8*(m/8)+7=m by omega] at this

theorem small_squarefree_part {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hs : Squarefree m)
    (h : m ≤ 65536) : Good (k^2*m) := by
  apply Good.scale _ hk
  by_cases h7 : m%8=7
  · exact seven_small h h7
  · exact nonexceptional hm hs h7

theorem through_65536 {n : ℕ} (hn : 0 < n) (h : n ≤ 65536) : Good n := by
  obtain ⟨m,k,hm,hk,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hle := Nat.le_mul_of_pos_left m (show 0 < k^2 by positivity)
  rw [← he]
  exact small_squarefree_part hk hm hs (by omega)

theorem remaining_iff :
    (∀ n : ℕ, 0 < n → Good n) ↔
      ∀ m : ℕ, 65536 < m → Squarefree m → m%8 = 7 → ¬EasyNorm m → DivisorCover m := by
  rw [reduction]
  constructor
  · exact fun h m _ => h m
  intro h m hs h7 he
  rcases le_or_gt m 65536 with hm|hm
  · exact (divisor_criterion h7).mp (seven_small hm h7)
  exact h m hm hs h7 he

end FourSquares13

#print axioms FourSquares13.through_65536
#print axioms FourSquares13.remaining_iff
