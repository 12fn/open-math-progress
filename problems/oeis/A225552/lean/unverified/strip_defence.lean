namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma bottom_reply {n : ℕ} {w q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (hb : bk.2 = 0 ∨ bk.2 = 1) (hw : 3 ≤ w.2) :
    ∃ b, BMove n w q bk b ∧ (b.2 = 0 ∨ b.2 = 1) := by
  let c : ℤ := if bk.1 = 0 then 1 else bk.1-1
  have hc : 0 ≤ c ∧ c < n ∧ c ≠ bk.1 ∧ |c-bk.1| ≤ 1 := by
    dsimp [c]
    split <;> simp only [OnBoard,abs_le] at * <;> omega
  have hf : 0 ≤ 1-bk.2 ∧ 1-bk.2 < n ∧ 1-bk.2 ≠ bk.2 := by
    omega
  by_cases h₁ : BMove n w q bk (c,bk.2)
  · exact ⟨(c,bk.2),h₁,hb⟩
  by_cases h₂ : BMove n w q bk (bk.1,1-bk.2)
  · exact ⟨(bk.1,1-bk.2),h₂,by dsimp; omega⟩
  refine ⟨(c,1-bk.2),?_,by dsimp; omega⟩
  simp only [BMove, OnBoard, KAdj, abs_le, ne_eq, Prod.ext_iff,
    attacked_coordinates] at h₁ h₂ ⊢
  simp only [OnBoard,abs_le] at hc hboard
  omega

lemma bottom_not_win {n k : ℕ} {wk q bk : ℤ × ℤ} (hn : 2 ≤ n)
    (hboard : OnBoard n bk) (hb : bk.2 = 0 ∨ bk.2 = 1)
    (hfar : (k:ℤ)+3 ≤ wk.2) : ¬ Win n k wk q bk := by
  intro h
  induction k generalizing wk q bk with
  | zero => exact h
  | succ k ih =>
    obtain ⟨w,r,hm,_,hnext⟩ := h
    have hd := (wmove_king_distance hm).2
    obtain ⟨b,hmove,hb'⟩ := bottom_reply (w:=w) (q:=r) hn hboard hb (by
      simp only [abs_le] at hd
      push_cast at hfar
      omega)
    exact ih hmove.1 hb' (by
      simp only [abs_le] at hd
      push_cast at hfar
      omega) (hnext b hmove).2

lemma linear_lower_bound {n : ℕ} (hn : 3 ≤ n) : n-3 ≤ a n := by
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
  have hnwin := bottom_not_win (wk:=wk) (q:=q) (bk:=bk) (k:=Nat.find hex)
    (by omega) hs.2.2.1 (by dsimp [bk]; omega)
  have hsmall : n-3 ≤ Nat.find hex := by
    by_contra h
    apply hnwin ?_ (Nat.find_spec hex)
    dsimp [wk]
    omega
  omega

end OMA.A225552Work
