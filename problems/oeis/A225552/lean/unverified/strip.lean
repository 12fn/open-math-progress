namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma strip_black {n : ℕ} {y z x t : ℤ} {b : ℤ × ℤ}
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y-2) (hz : y-1 ≤ z)
    (h : BMove n (1,y) (2,z) (x,t) b) :
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y-2 ∧ b ≠ (2,z) := by
  simp only [BMove, OnBoard, KAdj, abs_le, ne_eq, Prod.ext_iff,
    attacked_coordinates] at h
  simp only [ne_eq, Prod.ext_iff]
  omega

lemma strip_checked_black {n : ℕ} {y : ℤ} {b : ℤ × ℤ}
    (h : BMove n (1,y) (2,y-2) (0,y-2) b) :
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ b.2 ≤ y-3 ∧ b ≠ (2,y-2) := by
  simp only [BMove, OnBoard, KAdj, abs_le, ne_eq, Prod.ext_iff,
    attacked_coordinates] at h
  simp only [ne_eq, Prod.ext_iff]
  omega

lemma strip_king_move {n : ℕ} {y z x t : ℤ}
    (hn : 3 ≤ n) (hy : 3 ≤ y ∧ y < n)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : t ≤ y-3) :
    WMove n (1,y) (2,z) (x,t) (1,y-1) (2,z) := by
  apply Or.inl
  simp [OnBoard, KAdj, abs_le, ne_eq, Prod.ext_iff]
  omega

lemma strip_rook_move {n : ℕ} {y z z' x t : ℤ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hz' : 0 ≤ z' ∧ z' < n) (hn : 3 ≤ n)
    (hne : z' ≠ z) :
    WMove n (1,y) (2,z) (x,t) (1,y) (2,z') := by
  rw [wmove_decomposed]
  apply Or.inr
  simp [OnBoard, ne_eq, Prod.ext_iff, attacked_coordinates]
  omega

lemma strip_has_reply {n : ℕ} {y z x t : ℤ}
    (hn : 3 ≤ n) (hy : 2 ≤ y) (hx : 0 ≤ x ∧ x ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ y-2 ∧ t < n) (hz : y-1 ≤ z) :
    ∃ b, BMove n (1,y) (2,z) (x,t) b := by
  refine ⟨(1-x,t),?_⟩
  simp only [BMove, OnBoard, KAdj, abs_le, ne_eq, Prod.ext_iff,
    attacked_coordinates]
  omega


lemma strip_win (n Y : ℕ) (hn : 3 ≤ n) (hy : 2 ≤ Y ∧ Y < n)
    (z x t : ℤ) (hz : (Y:ℤ)-1 ≤ z ∧ z < n)
    (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ (Y:ℤ)-2) :
    Win n (3*Y-4) (1,Y) (2,z) (x,t) := by
  induction Y using Nat.strong_induction_on generalizing z x t with
  | h Y ih =>
    have down : ∀ z x t : ℤ, (Y:ℤ)-2 ≤ z → z < n →
        0 ≤ x ∧ x ≤ 1 → 0 ≤ t ∧ t ≤ (Y:ℤ)-3 →
        Win n (3*Y-6) (1,Y) (2,z) (x,t) := by
      intro z x t hzlo hzhi hx ht
      have hY : 3 ≤ Y := by omega
      have he : 3*Y-6 = (3*(Y-1)-4)+1 := by omega
      rw [he]
      have hw : WMove n (1,Y) (2,z) (x,t) (1,((Y-1:ℕ):ℤ)) (2,z) := by
        convert strip_king_move hn (show (3:ℤ) ≤ Y ∧ (Y:ℤ) < n by omega) hx ht.2 using 1 <;> congr 1 <;> omega
      refine ⟨(1,((Y-1:ℕ):ℤ)),(2,z),hw,Or.inr ?_,?_⟩
      · apply strip_has_reply hn (by omega) hx (by omega) (by omega)
      · intro b hb
        have hb' := strip_black hx (show t ≤ ((Y-1:ℕ):ℤ)-2 by omega)
          (show ((Y-1:ℕ):ℤ)-1 ≤ z by omega) hb
        refine ⟨hb'.2.2.2,?_⟩
        exact ih (Y-1) (by omega) (by omega) z b.1 b.2 (by omega)
          ⟨hb'.1,hb'.2.1⟩ ⟨hb.1.2.2.1,hb'.2.2.1⟩
    have good : ∀ z x t : ℤ, (Y:ℤ)-1 ≤ z ∧ z < n →
        0 ≤ x ∧ x ≤ 1 → 0 ≤ t ∧ t ≤ (Y:ℤ)-2 →
        (t < (Y:ℤ)-2 ∨ x = 0) →
        Win n (3*Y-5) (1,Y) (2,z) (x,t) := by
      intro z x t hz hx ht hg
      by_cases hfar : t ≤ (Y:ℤ)-3
      · exact win_of_le (by omega) (down z x t (by omega) hz.2 hx ⟨ht.1,hfar⟩)
      · have hte : t = (Y:ℤ)-2 := by omega
        have hxe : x = 0 := by omega
        subst t
        subst x
        have he : 3*Y-5 = (3*Y-6)+1 := by omega
        rw [he]
        refine ⟨(1,Y),(2,(Y:ℤ)-2),?_,Or.inl ?_,?_⟩
        · exact strip_rook_move (by omega) (by omega) hn (by omega)
        · simp [attacked_coordinates]
        · intro b hb
          have hb' := strip_checked_black hb
          refine ⟨hb'.2.2.2,?_⟩
          exact down ((Y:ℤ)-2) b.1 b.2 (by omega) (by omega)
            ⟨hb'.1,hb'.2.1⟩ ⟨hb.1.2.2.1,hb'.2.2.1⟩
    by_cases hg : t < (Y:ℤ)-2 ∨ x = 0
    · exact win_of_le (by omega) (good z x t hz hx ht hg)
    · have hte : t = (Y:ℤ)-2 := by omega
      have hxe : x = 1 := by omega
      let z' : ℤ := if z = (Y:ℤ) then (Y:ℤ)-1 else Y
      have hz' : (Y:ℤ)-1 ≤ z' ∧ z' < n ∧ z' ≠ z := by
        dsimp [z']
        split <;> omega
      have he : 3*Y-4 = (3*Y-5)+1 := by omega
      rw [he]
      refine ⟨(1,Y),(2,z'),?_,Or.inr ?_,?_⟩
      · exact strip_rook_move hx (by omega) hn hz'.2.2
      · apply strip_has_reply hn (by omega) hx (by omega) hz'.1
      · intro b hb
        have hb' := strip_black hx ht.2 hz'.1 hb
        refine ⟨hb'.2.2.2,?_⟩
        apply good z' b.1 b.2 ⟨hz'.1,hz'.2.1⟩ ⟨hb'.1,hb'.2.1⟩
          ⟨hb.1.2.2.1,hb'.2.2.1⟩
        have hneq := hb.2.1.1
        simp only [ne_eq,Prod.ext_iff] at hneq
        omega

end OMA.A225552Work
