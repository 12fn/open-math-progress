namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma horizontal_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n bk) (hx : q.1 ≠ bk.1) (hy : q.2 = bk.2)
    (hno : ¬ ∃ b, BMove n w q bk b) : |w.1-bk.1| ≤ 1 := by
  by_contra hfar
  let c : ℤ := if bk.2 = 0 then 1 else bk.2-1
  have hc : 0 ≤ c ∧ c < n ∧ c ≠ bk.2 ∧ |bk.2-c| ≤ 1 := by
    dsimp [c]
    split <;> simp only [OnBoard,abs_le] at * <;> omega
  apply hno
  refine ⟨(bk.1,c),?_⟩
  simp only [BMove,OnBoard,KAdj,abs_le,ne_eq,Prod.ext_iff,
    attacked_coordinates]
  simp only [OnBoard,abs_le] at hb hc hfar
  omega

lemma vertical_mate_near {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hb : OnBoard n bk) (hx : q.1 = bk.1) (hy : q.2 ≠ bk.2)
    (hno : ¬ ∃ b, BMove n w q bk b) : |w.2-bk.2| ≤ 1 := by
  by_contra hfar
  let c : ℤ := if bk.1 = 0 then 1 else bk.1-1
  have hc : 0 ≤ c ∧ c < n ∧ c ≠ bk.1 ∧ |bk.1-c| ≤ 1 := by
    dsimp [c]
    split <;> simp only [OnBoard,abs_le] at * <;> omega
  apply hno
  refine ⟨(c,bk.2),?_⟩
  simp only [BMove,OnBoard,KAdj,abs_le,ne_eq,Prod.ext_iff,
    attacked_coordinates]
  simp only [OnBoard,abs_le] at hb hc hfar
  omega

lemma mate_keeps_king {n : ℕ} {wk q bk w r : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hm : WMove n wk q bk w r)
    (ha : Attacked w r bk) (hno : ¬ ∃ b, BMove n w r bk b) : w = wk := by
  have hsep := wmove_kings_separated hs hm
  have hdist := wmove_king_distance hm
  rcases hm with hk | hr
  · have he : r = q := hk.1
    subst r
    have hna := hs.2.2.2.2.2.2.2
    have halign :
        (q.1 ≠ bk.1 ∧ q.2 = bk.2 ∧ wk.2 = bk.2) ∨
        (q.1 = bk.1 ∧ q.2 ≠ bk.2 ∧ wk.1 = bk.1) := by
      rw [attacked_coordinates] at ha hna
      omega
    exfalso
    apply hsep
    rcases halign with hh | hv
    · have hclose := horizontal_mate_near hn hs.2.2.1 hh.1 hh.2.1 hno
      simp only [abs_le] at hclose hdist ⊢
      omega
    · have hclose := vertical_mate_near hn hs.2.2.1 hv.1 hv.2.1 hno
      simp only [abs_le] at hclose hdist ⊢
      omega
  · exact hr.1

lemma bottom_not_win_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hb : bk.2 = 0 ∨ bk.2 = 1)
    (hfar : (k:ℤ)+2 ≤ wk.2) : ¬ Win n k wk q bk := by
  intro h
  induction k generalizing wk q bk with
  | zero => exact h
  | succ k ih =>
    obtain ⟨w,r,hm,hcheck,hnext⟩ := h
    have hd := (wmove_king_distance hm).2
    cases k with
    | zero =>
      have hno : ¬ ∃ b, BMove n w r bk b := by
        rintro ⟨b,hb'⟩
        exact (hnext b hb').2
      have he := mate_keeps_king hn hs hm (hcheck.resolve_right hno) hno
      obtain ⟨b,hbm,_⟩ := bottom_reply (w:=w) (q:=r) hn hs.2.2.1 hb (by
        rw [he]
        norm_num at hfar
        exact hfar)
      exact hno ⟨b,hbm⟩
    | succ k =>
      obtain ⟨b,hmove,hb'⟩ := bottom_reply (w:=w) (q:=r) hn hs.2.2.1 hb (by
        simp only [abs_le] at hd
        push_cast at hfar
        omega)
      exact ih (start_after_moves hs hm hmove (hnext b hmove).1) hb' (by
        simp only [abs_le] at hd
        push_cast at hfar ⊢
        omega) (hnext b hmove).2

lemma linear_lower_bound_sharp {n : ℕ} (hn : 3 ≤ n) : n-2 ≤ a n := by
  classical
  let wk : ℤ × ℤ := (1,((n-1:ℕ):ℤ))
  let q : ℤ × ℤ := (2,((n-2:ℕ):ℤ))
  let bk : ℤ × ℤ := (0,0)
  have hs : Start n wk q bk := by
    dsimp [wk,q,bk]
    simp [Start,OnBoard,KAdj,attacked_coordinates,abs_le,Prod.ext_iff]
    omega
  have hw : Win n (3*(n-1)-4) wk q bk := by
    apply strip_win n (n-1) hn (by omega) ((n-2:ℕ):ℤ) 0 0 <;> omega
  have hex : ∃ k, Win n k wk q bk := ⟨_,hw⟩
  have hleast : IsLeast {k | Win n k wk q bk} (Nat.find hex) := by
    exact ⟨Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩
  have hle := least_length_le_a hs hleast
  have hnwin := bottom_not_win_sharp (wk:=wk) (q:=q) (bk:=bk) (k:=Nat.find hex)
    (by omega) hs (by dsimp [bk]; omega)
  have hsmall : n-2 ≤ Nat.find hex := by
    by_contra h
    apply hnwin ?_ (Nat.find_spec hex)
    dsimp [wk]
    omega
  omega

end OMA.A225552Work
