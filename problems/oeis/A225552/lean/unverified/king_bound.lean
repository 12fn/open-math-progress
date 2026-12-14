namespace OMA.A225552Work
open OMA.S_oeis_a225552

set_option maxHeartbeats 2000000 in
lemma row_strip_reply {n : ℕ} {w q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n)
    (hrows : 0 ≤ lo ∧ lo+1 < n) (hboard : OnBoard n bk) (hb : bk.2 = lo ∨ bk.2 = lo+1) (hw : lo+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧ (b.2 = lo ∨ b.2 = lo+1) := by
  let c : ℤ := if bk.1 = 0 then 1 else bk.1-1
  have hc : 0 ≤ c ∧ c < n ∧ c ≠ bk.1 ∧ |c-bk.1| ≤ 1 := by
    dsimp [c]
    split <;> simp only [OnBoard,abs_le] at * <;> omega
  have hf : 0 ≤ 2*lo+1-bk.2 ∧ 2*lo+1-bk.2 < n ∧ 2*lo+1-bk.2 ≠ bk.2 := by
    omega
  by_cases h₁ : BMove n w q bk (c,bk.2)
  · exact ⟨(c,bk.2),h₁,hb⟩
  by_cases h₂ : BMove n w q bk (bk.1,2*lo+1-bk.2)
  · exact ⟨(bk.1,2*lo+1-bk.2),h₂,by dsimp; omega⟩
  refine ⟨(c,2*lo+1-bk.2),?_,by dsimp; omega⟩
  simp only [BMove, OnBoard, KAdj, abs_le, ne_eq, Prod.ext_iff,
    attacked_coordinates] at h₁ h₂ ⊢
  simp only [OnBoard,abs_le] at hc hboard
  omega


lemma row_strip_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} {lo : ℤ} (hn : 2 ≤ n)
    (hrows : 0 ≤ lo ∧ lo+1 < n) (hs : Start n wk q bk) (hb : bk.2 = lo ∨ bk.2 = lo+1)
    (hfar : lo+(k:ℤ)+2 ≤ wk.2) : ¬ Win n k wk q bk := by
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
      obtain ⟨b,hbm,_⟩ := row_strip_reply (w:=w) (q:=r) hn hrows hs.2.2.1 hb (by
        rw [he]
        norm_num at hfar
        omega)
      exact hno ⟨b,hbm⟩
    | succ k =>
      obtain ⟨b,hmove,hb'⟩ := row_strip_reply (w:=w) (q:=r) hn hrows hs.2.2.1 hb (by
        simp only [abs_le] at hd
        push_cast at hfar
        omega)
      exact ih (start_after_moves hs hm hmove (hnext b hmove).1) hb' (by
        simp only [abs_le] at hd
        push_cast at hfar ⊢
        omega) (hnext b hmove).2


lemma win_king_y_bound {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hw : Win n k wk q bk) : wk.2-bk.2 ≤ (k:ℤ)+1 := by
  by_contra hfar
  let lo : ℤ := if bk.2 = 0 then 0 else bk.2-1
  have hb := hs.2.2.1
  have hrows : 0 ≤ lo ∧ lo+1 < n := by
    dsimp [lo]
    split <;> simp only [OnBoard] at hb <;> omega
  have hin : bk.2 = lo ∨ bk.2 = lo+1 := by
    dsimp [lo]
    split <;> omega
  exact row_strip_not_win hn hrows hs hin (by dsimp [lo]; split <;> omega) hw

def reflectY (n : ℕ) (s : ℤ × ℤ) : ℤ × ℤ := (s.1,(n:ℤ)-1-s.2)

lemma reflectYInvolution (n : ℕ) : SquareInvolution n (reflectY n) where
  inv s := by apply Prod.ext; rfl; simp only [reflectY]; omega
  board s := by simp only [reflectY,OnBoard]; omega
  adj s t := by simp only [reflectY,KAdj,ne_eq,Prod.ext_iff,abs_le]; omega
  attack w q b := by simp only [attacked_coordinates,reflectY]; omega

lemma win_requires_king_distance_sharp {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hs : Start n wk q bk) (hw : Win n k wk q bk) :
    |wk.1-bk.1| ≤ (k:ℤ)+1 ∧ |wk.2-bk.2| ≤ (k:ℤ)+1 := by
  have hy := win_king_y_bound hn hs hw
  have hy' := win_king_y_bound hn
    (((reflectYInvolution n).start wk q bk).mpr hs)
    ((reflectYInvolution n).win_forward hw)
  have hswap := ((swapInvolution n).start wk q bk).mpr hs
  have wswap := (swapInvolution n).win_forward hw
  have hx := win_king_y_bound hn hswap wswap
  have hx' := win_king_y_bound hn
    (((reflectYInvolution n).start wk.swap q.swap bk.swap).mpr hswap)
    ((reflectYInvolution n).win_forward wswap)
  simp only [reflectY,Prod.fst_swap,Prod.snd_swap] at hx hx' hy'
  simp only [abs_le]
  omega

end OMA.A225552Work
