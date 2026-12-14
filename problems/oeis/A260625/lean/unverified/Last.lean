
namespace FourSquares13

theorem dense_residual {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ k > N, 65536 < k ∧ Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧
      ¬EasyNorm k ∧ DivisorCover k := by
  obtain ⟨k,hk,hks,hk7,he,hg,hb⟩ := dense_escaping hs h7 hm 22 (N+65536)
  refine ⟨k,by omega,by omega,hks,hk7,he,?_,(divisor_criterion hk7).mp hg⟩
  have hex : ∀ D : ℕ, 0 < D → D ≤ 22 → (∃ x y : ℤ, (k:ℤ)=x^2+D*y^2) → False := by
    rintro D hd hd' ⟨x,y,h⟩
    have hxy : k = x.natAbs^2 + D*y.natAbs^2 := by
      zify
      simpa only [sq_abs] using h
    exact hb _ _ _ hxy (fun q _ hq => (Nat.le_of_dvd hd hq).trans hd')
  rintro (h6|h22|⟨h14,a,b,hab,ha,hb'⟩)
  · exact hex 6 (by decide) (by decide) (diagonal_norm (.inl rfl) hk7 h6)
  · exact hex 22 (by decide) (by decide) (diagonal_norm (.inr rfl) hk7 h22)
  · apply hex 14 (by decide) (by decide)
    rw [hab] at h14 ⊢
    exact_mod_cast mixed_norm ha hb' h14

theorem residual_iff_sun :
    (∀ m : ℕ, 65536 < m → Squarefree m → m%8 = 7 → ¬EasyNorm m → DivisorCover m) ↔
      Sun413ii :=
  remaining_iff.symm.trans sun_equivalence

end FourSquares13
#print axioms FourSquares13.dense_residual
#print axioms FourSquares13.residual_iff_sun
