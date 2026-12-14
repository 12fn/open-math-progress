import D61
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


variable {ι : Type} {I : Finset ι} {τ : ℝ} {u : ι → ZMod P}

theorem origin_mass (ht : 0 < τ) (hm : 4*τ*P ≤ ∑ t : ZMod P, counts A Y t)
    (he : ∑ i ∈ I, err A Y (u i) ≤ P*τ^2) :
    τ*P ≤ ∑ t ∈ origins A Y τ I u, counts A Y t := by
  have hh := sum_le_sum (s := univ) (fun t _ => local_cost (A:=A) (Y:=Y) (I:=I) (u:=u) ht t)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,ZMod.card,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_comm
    (s:=univ) (t:=I)] at hh
  unfold err at he
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh,he,mul_le_mul_of_nonneg_left hm ht.le]

theorem many_origins {H : ℕ} (ht : 0 < τ) (hm : 4*τ*P ≤ ∑ t : ZMod P, counts A Y t)
    (hb : ∑ z : ZMod P, power A Y z^2 ≤ budget H)
    (he : ∑ i ∈ I, err A Y (u i) ≤ P*τ^2) :
    τ^2/budget H*P ≤ ((origins A Y τ I u).card:ℝ) := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have hh := pow_le_pow_left₀ (by positivity) (origin_mass ht hm he) 2
  have he' := hh.trans (sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity)))
  rw [counts_sq] at he'
  have h := he'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hp.le)
    (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (budget_pos H)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h]

end

end A239428.Spectrum
