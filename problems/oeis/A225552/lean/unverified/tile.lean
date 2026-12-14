namespace OMA.A225552Work
open OMA.S_oeis_a225552

set_option maxHeartbeats 2000000 in
lemma tile_reply {n : ℕ} {w q bk : ℤ × ℤ} {x y : ℤ}
    (htile : 0 ≤ x ∧ x+1 < n ∧ 0 ≤ y ∧ y+1 < n)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hw : y+3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧
      (b.1 = x ∨ b.1 = x+1) ∧ (b.2 = y ∨ b.2 = y+1) := by
  let c := 2*x+1-bk.1
  let d := 2*y+1-bk.2
  by_cases h₁ : BMove n w q bk (c,bk.2)
  · exact ⟨(c,bk.2),h₁,by dsimp [c]; omega,hb.2⟩
  by_cases h₂ : BMove n w q bk (bk.1,d)
  · exact ⟨(bk.1,d),h₂,hb.1,by dsimp [d]; omega⟩
  refine ⟨(c,d),?_,by dsimp [c]; omega,by dsimp [d]; omega⟩
  by_contra h₃
  have cover : ∀ b : ℤ × ℤ, OnBoard n b → KAdj bk b → b.2 ≤ y+1 →
      ¬ BMove n w q bk b → q ≠ b ∧ (q.1 = b.1 ∨ q.2 = b.2) := by
    intro b hboard hadj hy hno
    have hne : b ≠ w := by intro he; subst b; omega
    have hka : ¬ KAdj b w := by
      intro hk
      have hd := hk.2.2
      simp only [abs_le] at hd
      omega
    have hcap : q ≠ b := by
      intro he
      apply hno
      exact ⟨hboard,hadj,hne,hka,Or.inl he.symm⟩
    have ha : Attacked w q b := by
      by_contra h
      exact hno ⟨hboard,hadj,hne,hka,Or.inr h⟩
    exact ⟨hcap,reach_aligned ha⟩
  have hc₁ := cover (c,bk.2) (by dsimp [OnBoard,c]; omega)
    (by simp only [KAdj,ne_eq,Prod.ext_iff,abs_le,c]; omega) (by omega) h₁
  have hc₂ := cover (bk.1,d) (by dsimp [OnBoard,d]; omega)
    (by simp only [KAdj,ne_eq,Prod.ext_iff,abs_le,d]; omega) (by dsimp [d]; omega) h₂
  have hc₃ := cover (c,d) (by dsimp [OnBoard,c,d]; omega)
    (by simp only [KAdj,ne_eq,Prod.ext_iff,abs_le,c,d]; omega) (by dsimp [d]; omega) h₃
  simp only [ne_eq,Prod.ext_iff,c,d] at hc₁ hc₂ hc₃
  omega


lemma tile_not_win {n k m : ℕ} {wk q bk : ℤ × ℤ} {x y : ℤ}
    (htile : (m:ℤ) ≤ x ∧ x+1 < n-m ∧ (m:ℤ) ≤ y ∧ y+1 < n-m)
    (hs : Start n wk q bk)
    (hb : (bk.1 = x ∨ bk.1 = x+1) ∧ (bk.2 = y ∨ bk.2 = y+1))
    (hfar : y+(k:ℤ)-m+3 ≤ wk.2) : ¬ Win n k wk q bk := by
  intro hw
  induction k generalizing wk q bk with
  | zero => exact hw
  | succ k ih =>
    by_cases hkm : k+1 ≤ m
    · exact interior_not_win hs (by push_cast; omega) hw
    obtain ⟨w,r,hm,hcheck,hnext⟩ := hw
    have hd := (wmove_king_distance hm).2
    simp only [abs_le] at hd
    obtain ⟨b,hbm,hb'⟩ := tile_reply (n:=n) (w:=w) (q:=r) (by omega) hb (by
      push_cast at hfar
      omega)
    exact ih (start_after_moves hs hm hbm (hnext b hbm).1) hb' (by
      push_cast at hfar
      omega) (hnext b hbm).2

lemma win_king_y_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : Win n k wk q bk)
    (hmargin : (m:ℤ)+1 ≤ bk.1 ∧ bk.1 < n-m ∧
      (m:ℤ)+1 ≤ bk.2 ∧ bk.2 < n-m) :
    wk.2-bk.2+m ≤ (k:ℤ)+1 := by
  by_contra h
  exact tile_not_win (m:=m) (x:=bk.1-1) (y:=bk.2-1)
    (by omega) hs (by omega) (by omega) hw

lemma win_requires_king_distance_margin {n k m : ℕ} {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hw : Win n k wk q bk)
    (hmargin : (m:ℤ)+1 ≤ bk.1 ∧ bk.1 < n-m-1 ∧
      (m:ℤ)+1 ≤ bk.2 ∧ bk.2 < n-m-1) :
    |wk.1-bk.1|+m ≤ (k:ℤ)+1 ∧ |wk.2-bk.2|+m ≤ (k:ℤ)+1 := by
  have hy := win_king_y_margin (m:=m) hs hw (by omega)
  have hy' := win_king_y_margin (m:=m)
    (((reflectYInvolution n).start wk q bk).mpr hs)
    ((reflectYInvolution n).win_forward hw) (by dsimp [reflectY]; omega)
  have hswap := ((swapInvolution n).start wk q bk).mpr hs
  have wswap := (swapInvolution n).win_forward hw
  have hx := win_king_y_margin (m:=m) hswap wswap (by dsimp; omega)
  have hx' := win_king_y_margin (m:=m)
    (((reflectYInvolution n).start wk.swap q.swap bk.swap).mpr hswap)
    ((reflectYInvolution n).win_forward wswap) (by dsimp [reflectY]; omega)
  simp only [reflectY,Prod.fst_swap,Prod.snd_swap] at hx hx' hy'
  constructor
  · have ha : |wk.1-bk.1| ≤ (k:ℤ)+1-m := by rw [abs_le]; constructor <;> omega
    omega
  · have ha : |wk.2-bk.2| ≤ (k:ℤ)+1-m := by rw [abs_le]; constructor <;> omega
    omega

end OMA.A225552Work
