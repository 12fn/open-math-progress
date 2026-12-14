namespace OMA.A225552Work
open OMA.S_oeis_a225552

def rankStep (n : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ)) (p : Position) : Prop :=
  0 < rank p ∧ WMove n p.1 p.2.1 p.2.2 (policy p).1 (policy p).2 ∧
    nonStalemate n (policy p).1 (policy p).2 p.2.2 ∧
    ∀ b ∈ squares n, BMove n (policy p).1 (policy p).2 p.2.2 b →
      b ≠ (policy p).2 ∧ rank ((policy p).1,(policy p).2,b) < rank p

instance (n : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ)) (p : Position) :
    Decidable (rankStep n rank policy p) := by
  unfold rankStep
  infer_instance

lemma win_of_rank_certificate (n : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ))
    (h : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rankStep n rank policy p) :
    ∀ p, Start n p.1 p.2.1 p.2.2 → Win n (rank p) p.1 p.2.1 p.2.2 := by
  intro p hs
  generalize he : rank p = k
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    obtain ⟨hpos, hw, hm, hb⟩ := h p (start_mem_positions hs) hs
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨(policy p).1, (policy p).2, hw,
        (nonStalemate_iff _ _ _ _).mp hm, ?_⟩
      intro b hmove
      obtain ⟨hc,hr⟩ := hb b ((mem_squares _ _).mpr hmove.1) hmove
      refine ⟨hc, ?_⟩
      have hs' := start_after_moves hs hw hmove hc
      have hw' := ih (rank ((policy p).1,(policy p).2,b)) (by omega)
        ((policy p).1,(policy p).2,b) hs' rfl
      exact win_of_le (by omega) hw'

lemma a_le_of_all_start_win {n k : ℕ}
    (h : ∀ wk q bk, Start n wk q bk → Win n k wk q bk) : a n ≤ k := by
  apply csSup_le'
  rintro j ⟨wk,q,bk,hs,hj⟩
  exact hj.2 (show k ∈ {j | Win n j wk q bk} from h wk q bk hs)


lemma a_le_of_rank_certificate (n k : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ))
    (hc : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rankStep n rank policy p)
    (hb : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rank p ≤ k) : a n ≤ k := by
  apply a_le_of_all_start_win
  intro wk q bk hs
  exact win_of_le (hb (wk,q,bk) (start_mem_positions hs) hs)
    (win_of_rank_certificate n rank policy hc (wk,q,bk) hs)


def lowerRankStep (n : ℕ) (rank : Position → ℕ) (p : Position) : Prop :=
  ∀ m ∈ candidates n p.1 p.2.1,
    WMove n p.1 p.2.1 p.2.2 m.1 m.2 → nonStalemate n m.1 m.2 p.2.2 →
      rank p ≤ 1 ∨ ∃ b ∈ squares n, BMove n m.1 m.2 p.2.2 b ∧
        (b = m.2 ∨ rank p ≤ rank (m.1,m.2,b)+1)

instance (n : ℕ) (rank : Position → ℕ) (p : Position) :
    Decidable (lowerRankStep n rank p) := by
  unfold lowerRankStep
  infer_instance

lemma rank_le_of_win (n : ℕ) (rank : Position → ℕ)
    (hc : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → lowerRankStep n rank p)
    {k : ℕ} {wk q bk : ℤ × ℤ} (hs : Start n wk q bk) (hw : Win n k wk q bk) :
    rank (wk,q,bk) ≤ k := by
  induction k generalizing wk q bk with
  | zero => exact False.elim hw
  | succ k ih =>
    obtain ⟨w,r,hmove,hm,hb⟩ := hw
    have hstep := hc (wk,q,bk) (start_mem_positions hs) hs
      (w,r) (wmove_mem_candidates hmove) hmove ((nonStalemate_iff _ _ _ _).mpr hm)
    rcases hstep with hsmall | ⟨b,_,hbm,hcap | hrank⟩
    · omega
    · exact False.elim ((hb b hbm).1 hcap)
    · have hs' := start_after_moves hs hmove hbm (hb b hbm).1
      have hn := ih hs' (hb b hbm).2
      change rank (wk,q,bk) ≤ rank (w,r,b)+1 at hrank
      omega

lemma a_eq_of_rank_certificates (n t : ℕ) (rank : Position → ℕ)
    (policy : Position → (ℤ × ℤ) × (ℤ × ℤ))
    (hu : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rankStep n rank policy p)
    (hl : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → lowerRankStep n rank p)
    (hb : ∀ p ∈ positions n, Start n p.1 p.2.1 p.2.2 → rank p ≤ t)
    (he : ∃ wk q bk, Start n wk q bk ∧ rank (wk,q,bk) = t) : a n = t := by
  apply Nat.le_antisymm (a_le_of_rank_certificate n t rank policy hu hb)
  obtain ⟨wk,q,bk,hs,hr⟩ := he
  have hw := win_of_rank_certificate n rank policy hu (wk,q,bk) hs
  have hleast : IsLeast {j | Win n j wk q bk} (rank (wk,q,bk)) := by
    refine ⟨hw,?_⟩
    intro j hj
    exact rank_le_of_win n rank hl hs hj
  simpa only [hr] using least_length_le_a hs hleast

end OMA.A225552Work
