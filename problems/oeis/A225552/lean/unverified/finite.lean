namespace OMA.A225552Work
open OMA.S_oeis_a225552

abbrev Position := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

def squares (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).image
    (fun p => ((p.1 : ℤ), (p.2 : ℤ)))

lemma mem_squares (n : ℕ) (s : ℤ × ℤ) : s ∈ squares n ↔ OnBoard n s := by
  simp only [squares, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
    unfold OnBoard
    dsimp
    omega
  · intro h
    refine ⟨(s.1.toNat,s.2.toNat), ⟨?_,?_⟩,?_⟩
    · have := h.1; have := h.2.1; omega
    · have := h.2.2.1; have := h.2.2.2; omega
    · apply Prod.ext
      · have := h.1; dsimp; omega
      · have := h.2.2.1; dsimp; omega

def positions (n : ℕ) : Finset Position :=
  squares n ×ˢ squares n ×ˢ squares n

lemma mem_positions (n : ℕ) (p : Position) :
    p ∈ positions n ↔ OnBoard n p.1 ∧ OnBoard n p.2.1 ∧ OnBoard n p.2.2 := by
  simp only [positions, Finset.mem_product, mem_squares]

lemma start_mem_positions {n : ℕ} {wk q bk : ℤ × ℤ} (h : Start n wk q bk) :
    (wk,q,bk) ∈ positions n :=
  (mem_positions _ _).mpr ⟨h.1,h.2.1,h.2.2.1⟩

def candidates (n : ℕ) (wk q : ℤ × ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (squares n).image (fun w => (w,q)) ∪ (squares n).image (fun r => (wk,r))

lemma wmove_mem_candidates {n : ℕ} {wk q bk w r : ℤ × ℤ}
    (h : WMove n wk q bk w r) : (w,r) ∈ candidates n wk q := by
  rcases h with hk | hr
  · apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨w, (mem_squares n w).mpr hk.2.1,
      by simp only [hk.1]⟩
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨r, (mem_squares n r).mpr hr.2.1,
      by simp only [hr.1]⟩

def nonStalemate (n : ℕ) (wk q bk : ℤ × ℤ) : Prop :=
  Attacked wk q bk ∨ ∃ b ∈ squares n, BMove n wk q bk b

instance (n : ℕ) (wk q bk : ℤ × ℤ) : Decidable (nonStalemate n wk q bk) := by
  unfold nonStalemate
  infer_instance

lemma nonStalemate_iff (n : ℕ) (wk q bk : ℤ × ℤ) :
    nonStalemate n wk q bk ↔ Attacked wk q bk ∨ ∃ b, BMove n wk q bk b := by
  constructor
  · rintro (h | ⟨b, _, hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b,hb⟩
  · rintro (h | ⟨b,hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b,(mem_squares n b).mpr hb.1,hb⟩

def winCheck (n : ℕ) : ℕ → Position → Bool
  | 0, _ => false
  | k+1, p => decide (∃ m ∈ candidates n p.1 p.2.1,
      WMove n p.1 p.2.1 p.2.2 m.1 m.2 ∧ nonStalemate n m.1 m.2 p.2.2 ∧
        ∀ b ∈ squares n, BMove n m.1 m.2 p.2.2 b →
          b ≠ m.2 ∧ winCheck n k (m.1,m.2,b) = true)

lemma winCheck_iff (n k : ℕ) (p : Position) :
    winCheck n k p = true ↔ Win n k p.1 p.2.1 p.2.2 := by
  induction k generalizing p with
  | zero => simp [winCheck,Win]
  | succ k ih =>
    simp only [winCheck, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨w,r⟩, _, hw, hm, hb⟩
      refine ⟨w,r,hw,(nonStalemate_iff _ _ _ _).mp hm,?_⟩
      intro b hmove
      obtain ⟨hc,hwin⟩ := hb b ((mem_squares n b).mpr hmove.1) hmove
      exact ⟨hc,(ih _).mp hwin⟩
    · rintro ⟨w,r,hw,hm,hb⟩
      refine ⟨(w,r),wmove_mem_candidates hw,hw,(nonStalemate_iff _ _ _ _).mpr hm,?_⟩
      intro b _ hmove
      exact ⟨(hb b hmove).1,(ih _).mpr (hb b hmove).2⟩

end OMA.A225552Work
