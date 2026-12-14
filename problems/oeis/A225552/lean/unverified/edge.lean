namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma mate_requires_edge {n : ℕ} {w q bk : ℤ × ℤ}
    (hboard : OnBoard n bk) (hsep : ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1))
    (ha : Attacked w q bk) (hno : ¬ ∃ b, BMove n w q bk b) :
    bk.1 = 0 ∨ bk.1 = n-1 ∨ bk.2 = 0 ∨ bk.2 = n-1 := by
  have cover : ∀ b : ℤ × ℤ, OnBoard n b → KAdj bk b →
      q.1 ≠ b.1 → q.2 ≠ b.2 →
      |b.1-w.1| ≤ 1 ∧ |b.2-w.2| ≤ 1 := by
    intro b hb hadj hx hy
    by_contra hfar
    apply hno
    refine ⟨b,hb,hadj,?_,?_,Or.inr ?_⟩
    · intro he
      subst b
      simp at hfar
    · exact fun h => hfar h.2
    · intro hattack
      exact (reach_aligned hattack).elim hx hy
  by_contra hedge
  obtain ⟨hxl,hxu,hyl,hyu⟩ := hboard
  have halign : (q.1 ≠ bk.1 ∧ q.2 = bk.2) ∨
      (q.1 = bk.1 ∧ q.2 ≠ bk.2) := by
    rw [attacked_coordinates] at ha
    omega
  rcases halign with hh | hv
  · have hp := cover (bk.1,bk.2+1) (by unfold OnBoard; dsimp; omega)
      (by simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega)
      hh.1 (by dsimp; omega)
    have hm := cover (bk.1,bk.2-1) (by unfold OnBoard; dsimp; omega)
      (by simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega)
      hh.1 (by dsimp; omega)
    simp only [abs_le] at hp hm hsep
    omega
  · have hp := cover (bk.1+1,bk.2) (by unfold OnBoard; dsimp; omega)
      (by simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega)
      (by dsimp; omega) hv.2
    have hm := cover (bk.1-1,bk.2) (by unfold OnBoard; dsimp; omega)
      (by simp only [KAdj, ne_eq, Prod.ext_iff, abs_le]; omega)
      (by dsimp; omega) hv.2
    simp only [abs_le] at hp hm hsep
    omega

lemma wmove_kings_separated {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : WMove n wk q bk w r) :
    ¬ (|w.1-bk.1| ≤ 1 ∧ |w.2-bk.2| ≤ 1) := by
  rcases hw with hk | hr
  · exact fun h => hk.2.2.2.2.2 ⟨hk.2.2.2.2.1,h⟩
  · rw [hr.1]
    exact fun h => hs.2.2.2.2.2.2.1 ⟨hs.2.2.2.2.2.1,h⟩

lemma interior_not_win {n k : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk)
    (hinterior : (k : ℤ) ≤ bk.1 ∧ bk.1 < n-k ∧
      (k : ℤ) ≤ bk.2 ∧ bk.2 < n-k) : ¬ Win n k wk q bk := by
  intro hw
  induction k generalizing wk q bk with
  | zero => exact hw
  | succ k ih =>
    obtain ⟨w,r,hmove,hm,hb⟩ := hw
    by_cases hex : ∃ b, BMove n w r bk b
    · obtain ⟨b,hmove'⟩ := hex
      have hs' := start_after_moves hs hmove hmove' (hb b hmove').1
      apply ih hs' ?_ (hb b hmove').2
      have hadj := hmove'.2.1.2
      simp only [abs_le] at hadj
      push_cast at hinterior
      omega
    · have he := mate_requires_edge hs.2.2.1 (wmove_kings_separated hs hmove)
        (hm.resolve_right hex) hex
      push_cast at hinterior
      omega

end OMA.A225552Work
