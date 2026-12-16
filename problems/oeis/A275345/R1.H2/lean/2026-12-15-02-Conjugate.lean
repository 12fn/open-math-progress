import CoreG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma prod_small {s : Multiset ℂ} (hs : s ≠ 0)
    (h : ∀ z ∈ s, ‖z‖ < 1) : ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, norm_mul]
    by_cases hn : s = 0
    · simpa [hn]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha
      (ih hn (fun z hz => h z (Multiset.mem_cons_of_mem hz))).le

lemma unit_outside {q : ℤ[X]} (hm : q.Monic) (hd : 0 < q.natDegree)
    (hq : IsUnit (q.eval 0)) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ aeval w q = 0 := by
  let f := q.map (Int.castRingHom ℂ)
  have hs := IsAlgClosed.splits f
  have hf : f.Monic := hm.map _
  have hn : f.roots ≠ 0 := by
    have hc := hs.natDegree_eq_card_roots
    unfold f at hc
    rw [hm.natDegree_map] at hc
    intro hz
    rw [show (q.map (Int.castRingHom ℂ)).roots = 0 from hz, Multiset.card_zero] at hc
    omega
  by_contra! h
  have hsm := prod_small hn (fun z hz => lt_of_not_ge fun he =>
    h z he (by
      rw [aeval_def, ← eval_map]
      exact (mem_roots hf.ne_zero).mp hz))
  have hc := congrArg (fun z : ℂ => ‖z‖) (hs.coeff_zero_eq_prod_roots_of_monic hf)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hc
  have h0 : ‖f.coeff 0‖ = 1 := by
    rcases Int.isUnit_iff.mp hq with h|h <;>
      simp [f, coeff_map, coeff_zero_eq_eval_zero (p := q), h]
  exact hsm.ne (hc.symm.trans h0)


variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.outside (h : MatchAt s t u) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ w ≠ 1 ∧
      aeval w (gen s.sum (counts s)) = aeval w (gen t.sum (counts t)) := by
  obtain ⟨w,hw,hz⟩ := unit_outside (minpoly.monic h.integral)
    (minpoly.natDegree_pos h.integral) (factor_unit h.left_dvd)
  have transfer (P : ℤ[X]) (hp : aeval u P = 0) : aeval w P = 0 := by
    obtain ⟨R,rfl⟩ := minpoly.isIntegrallyClosed_dvd h.integral hp
    rw [map_mul,hz,zero_mul]
  refine ⟨w,hw,?_,sub_eq_zero.mp ?_⟩
  · rintro rfl
    have hr := transfer (radix s) (radix_eval h.hs h.sn h.hu h.hv h.es)
    have h1 : (radix s).eval 1 = 0 := by
      apply Int.cast_injective (α := ℂ)
      rw [Int.cast_zero]
      simpa [aeval_def, eval₂_at_apply] using hr
    have hd := h.degree_bounds
    have hh := radix_at_one (s := s) (by omega)
    rw [h1,zero_mul] at hh
    have : (0 : ℤ) < (s.sum.factorial : ℤ) := by positivity
    omega
  · rw [← map_sub]
    exact transfer _ (by rw [map_sub,h.gen_eval, sub_self])

end
end Granvik
