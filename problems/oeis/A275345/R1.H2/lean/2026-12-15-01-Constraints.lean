import Growth
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma growth_max (s : Multiset ℕ) (j : ℕ) :
    growth s j ≤ (1+1/(j : ℝ))^s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons a s ih =>
    have h : 1+(a : ℝ)/j ≤ (1+1/(j : ℝ))^a := by
      have hx : -2 ≤ 1/(j : ℝ) := le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)
      simpa only [mul_one_div] using one_add_mul_le_pow hx a
    rw [Multiset.sum_cons, pow_add, show growth (a ::ₘ s) j =
      (1+(a : ℝ)/j)*growth s j by simp [growth]]
    exact mul_le_mul h ih ((show (0 : ℝ) ≤ 1+(s.sum : ℝ)/j by positivity).trans
      (growth_min s j)) (by positivity)

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.repeated (h : MatchAt s t u) : ∃ a ∈ s, 2 ≤ a := by
  by_contra! he
  have hh : ∀ a ∈ s, a = 1 := fun a ha => by have := h.hs a ha; have := he a ha; omega
  obtain ⟨j,_,hj⟩ := h.flip.growth_cross
  have hu := growth_max t j
  rw [← h.hd, Multiset.eq_replicate_card.mpr hh] at hu
  rw [Multiset.eq_replicate_card.mpr hh] at hj
  exact hj.not_ge (by simpa [growth] using hu)

lemma MatchAt.degree_bounds (h : MatchAt s t u) :
    2 ≤ (minpoly ℤ u).natDegree ∧ (minpoly ℤ u).natDegree + 3 ≤ s.sum := by
  obtain ⟨a,ha,ha'⟩ := h.repeated
  obtain ⟨b,hb,hb'⟩ := h.flip.repeated
  have := h.shorter ha hb
  exact ⟨min_degree h.hu h.hv h.integral, by omega⟩

lemma MatchAt.consistent_degree (h : MatchAt s t u) :
    ∃ g : ℕ, 2 ≤ g ∧ g+3 ≤ s.sum ∧ ∀ p : ℕ, p.Prime →
      ∃ q : (ZMod p)[X], q.Monic ∧ q.natDegree = g ∧
        q ∣ red p (radix s) ∧ q ∣ red p (radix t) := by
  refine ⟨_, h.degree_bounds.1,h.degree_bounds.2, ?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hm := minpoly.monic h.integral
  exact ⟨_, hm.map (Int.castRingHom (ZMod p)), hm.natDegree_map _, h.red_dvd p,
    h.flip.red_dvd p⟩

lemma MatchAt.proper_factor (h : MatchAt s t u) :
    ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ IsUnit (q.eval 0) ∧
      2 ≤ q.natDegree ∧ q.natDegree + 3 ≤ s.sum ∧
      q ∣ radix s ∧ q ∣ radix t ∧ aeval u q = 0 :=
  ⟨minpoly ℤ u, minpoly.monic h.integral, minpoly.irreducible h.integral,
    factor_unit h.left_dvd, h.degree_bounds.1, h.degree_bounds.2, h.left_dvd,
    h.flip.left_dvd, minpoly.aeval _ _⟩

lemma reduce_to_large (excl : ∀ (s t : Multiset ℕ) (u : ℝ), MatchAt s t u →
    2 ≤ s.card → 2 ≤ t.card → (∃ a ∈ s, 3 ≤ a) → ¬ Irreducible (radix s) →
    5 ≤ s.sum → False) : OMA.R_oeis_a275345_R1.H2 := by
  apply sufficient
  intro s t u h
  have he := h.degree_bounds
  have htot := h.hd
  rcases h.large_part with ⟨a,ha,h3⟩ | ⟨a,ha,h3⟩
  · exact excl s t u h h.multi h.flip.multi ⟨a,ha,h3⟩ (h.reducible ha h3) (by omega)
  · exact excl t s u h.flip h.flip.multi h.multi ⟨a,ha,h3⟩
      (h.flip.reducible ha h3) (by omega)

end
end Granvik
