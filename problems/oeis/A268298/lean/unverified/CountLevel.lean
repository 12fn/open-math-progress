import CountBound
open Finset OMA.S_oeis_a268298
namespace A268298


def squareOrTriple (n : ℕ) : Prop := ∃ m : ℕ, n=m^2 ∨ n=3*m^2

lemma square_or_triple {M : ℕ} (k : ℕ) (hm : IsSquare M) : squareOrTriple (3^k*M) := by
  obtain ⟨m,rfl⟩ := hm
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact ⟨3^j*m,.inl (by rw [pow_add];ring)⟩
  exact ⟨3^j*m,.inr (by rw [pow_succ,mul_comm 2 j,pow_mul];ring)⟩

lemma square_triple_card {R : ℕ} {S : Finset ℕ}
    (hc : ∀ n ∈ S, n ≤ R^30 ∧ squareOrTriple n) :
    (S.card:ℝ) ≤ 2*((R:ℝ)^15+1) := by
  let I := range (R^15+1)
  have h : S ⊆ I.image (fun m => m^2) ∪ I.image (fun m => 3*m^2) := by
    intro n hn
    obtain ⟨hu,m,hm⟩ := hc n hn
    have hl : m^2 ≤ R^30 := by omega
    have hi : m ∈ I := mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by rw [← pow_mul];exact hl)))
    rcases hm with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨m,hi,h.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨m,hi,h.symm⟩)
  have hh := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [← two_mul,show I.card=R^15+1 from card_range _] at hh
  exact_mod_cast hh

lemma tri_level {n R : ℕ} (hr : 2 ≤ R) (hR : triLog R < (R:ℝ)^6) (hu : 3*n ≤ R^30)
    (he : a n=1) : triCases R (triLog R) n ∨ squareOrTriple n := by
  by_cases hn : n=0
  · exact .inr ⟨0,.inl (by simp [hn])⟩
  obtain ⟨k,M,h3,hnM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by decide)
  by_cases hs : IsSquare M
  · rw [hnM]
    exact .inr (square_or_triple k hs)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (fun hx => h3 (by rw [hx];simp))
  have hM1 : M≠1 := fun h => hs (by rw [h];exact ⟨1,rfl⟩)
  have h := tri_needed (k:=k) (by omega : 1<M) h3 (by rwa [← hnM]) hs
  rw [← hnM] at h
  obtain ⟨i,j,hm,ht⟩ := h
  have hl := triLog_bound (by omega : 0<R)
  refine .inl (tri_route hr (by omega) hu (by linarith) hR ?_ hm ht)
  have h1 : (↑(3*n):ℝ) ≤ (R:ℝ)^30 := by exact_mod_cast hu
  have h2 := Real.log_le_log (by positivity : (0:ℝ) < 2*↑(3*n:ℕ))
    (by linarith [show (0:ℝ) ≤ R^30 by positivity] : 2*↑(3*n:ℕ) ≤ 18*(R:ℝ)^30)
  unfold triLog
  linarith

