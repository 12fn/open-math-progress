
namespace FourSquares13

lemma small_norm_good {D n : ℕ} (hn : n%8=7) (hd : D=6 ∨ D=14 ∨ D=22)
    (h : ∃ x y : ℤ, (n:ℤ) = x^2 + D*y^2) : Good n := by
  obtain ⟨x,y,hxy⟩ := h
  have e : n = x.natAbs^2 + D*y.natAbs^2 := by
    zify
    simpa only [Int.natCast_natAbs, sq_abs] using hxy
  have hy : 0 < y.natAbs := by
    by_contra! h0
    rw [show y.natAbs = 0 by omega] at e
    exact not_three hn x.natAbs 0 0 (by simpa using e)
  rcases hd with rfl | rfl | rfl
  · exact ⟨2*y.natAbs,y.natAbs,y.natAbs,x.natAbs,by omega,le_rfl,
      by rw [e]; ring,6*y.natAbs^2,by ring⟩
  · exact ⟨2*y.natAbs,3*y.natAbs,y.natAbs,x.natAbs,by omega,by omega,
      by rw [e]; ring,12*y.natAbs^2,by ring⟩
  · exact ⟨2*y.natAbs,3*y.natAbs,3*y.natAbs,x.natAbs,by omega,le_rfl,
      by rw [e]; ring,30*y.natAbs^2,by ring⟩

def EasyNorm (n : ℕ) : Prop :=
  Root 6 n ∨ Root 22 n ∨
  (Root 14 n ∧ ∃ a b : ℕ, n = a*b ∧ a%8 = 3 ∧ b%8 = 5)

lemma easy_good {n : ℕ} (hn : n%8=7) (h : EasyNorm n) : Good n := by
  rcases h with h6 | h22 | ⟨h14,a,b,rfl,ha,hb⟩
  · exact small_norm_good hn (Or.inl rfl) (diagonal_norm (.inl rfl) hn h6)
  · exact small_norm_good hn (Or.inr (.inr rfl)) (diagonal_norm (.inr rfl) hn h22)
  · exact small_norm_good hn (Or.inr (.inl rfl)) (mixed_norm ha hb h14)

theorem reduction :
    (∀ n : ℕ, 0 < n → Good n) ↔
      ∀ m : ℕ, Squarefree m → m%8 = 7 → ¬EasyNorm m → DivisorCover m := by
  rw [squarefree_reduction]
  constructor
  · exact fun h m hs h7 _ => h m hs h7
  intro h m hs h7
  by_cases he : EasyNorm m
  · exact (divisor_criterion h7).mp (easy_good h7 he)
  exact h m hs h7 he

end FourSquares13
#print axioms FourSquares13.reduction
