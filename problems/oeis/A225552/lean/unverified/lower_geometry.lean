namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma mate_requires_close {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (ha : Attacked w q bk)
    (hno : ¬ ∃ b, BMove n w q bk b) :
    |w.1-bk.1| ≤ 2 ∧ |w.2-bk.2| ≤ 2 := by
  by_contra hfar
  have safe : ∀ b : ℤ × ℤ, OnBoard n b → KAdj bk b →
      q.1 ≠ b.1 → q.2 ≠ b.2 → False := by
    intro b hboard' hadj hx hy
    apply hno
    refine ⟨b,hboard',hadj,?_,?_,Or.inr ?_⟩
    · intro he
      subst b
      simp only [KAdj, abs_le] at hadj
      simp only [abs_le] at hfar
      omega
    · intro hclose
      simp only [KAdj, abs_le] at hadj hclose
      simp only [abs_le] at hfar
      omega
    · intro hattack
      exact (reach_aligned hattack).elim hx hy
  have halign : (q.1 ≠ bk.1 ∧ q.2 = bk.2) ∨
      (q.1 = bk.1 ∧ q.2 ≠ bk.2) := by
    rw [attacked_coordinates] at ha
    omega
  obtain ⟨hxl,hxu,hyl,hyu⟩ := hboard
  rcases halign with hh | hv
  · by_cases hz : bk.2 = 0
    · apply safe (bk.1, bk.2+1)
      · unfold OnBoard; dsimp; omega
      · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
      · exact hh.1
      · dsimp; omega
    · apply safe (bk.1, bk.2-1)
      · unfold OnBoard; dsimp; omega
      · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
      · exact hh.1
      · dsimp; omega
  · by_cases hz : bk.1 = 0
    · apply safe (bk.1+1, bk.2)
      · unfold OnBoard; dsimp; omega
      · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
      · dsimp; omega
      · exact hv.2
    · apply safe (bk.1-1, bk.2)
      · unfold OnBoard; dsimp; omega
      · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega
      · dsimp; omega
      · exact hv.2

lemma wmove_king_distance {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : |wk.1-w.1| ≤ 1 ∧ |wk.2-w.2| ≤ 1 := by
  rcases h with hk | hr
  · exact hk.2.2.1.2
  · simp only [hr.1, sub_self, abs_zero]
    omega

lemma win_requires_king_distance {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hn : 2 ≤ n) (hboard : OnBoard n bk) (h : Win n k wk q bk) :
    |wk.1-bk.1| ≤ 2*(k : ℤ)+1 ∧ |wk.2-bk.2| ≤ 2*(k : ℤ)+1 := by
  induction k generalizing wk q bk with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨w,r,hw,hm,hb⟩ := h
    have hdist := wmove_king_distance hw
    by_cases hex : ∃ b, BMove n w r bk b
    · obtain ⟨b,hmove⟩ := hex
      have hnext := ih hmove.1 (hb b hmove).2
      have hbdis := hmove.2.1.2
      simp only [abs_le] at hdist hnext hbdis ⊢
      push_cast
      omega
    · have hmate := mate_requires_close hn hboard (hm.resolve_right hex) hex
      simp only [abs_le] at hdist hmate ⊢
      push_cast
      omega

end OMA.A225552Work
