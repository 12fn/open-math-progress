import Strong
namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem price_small (hk : 0 < K) (hl : 0 < L) (hz : 1 < Z) :
    Joint.price K L * (K*Real.log Z) ≤ width Z L / 8 := by
  have hw := width_pos hz hl
  have ht : 4*(L:ℝ)*K ≤ cells K L := by unfold Joint.cells;push_cast;linarith
  have hp : 0 < (cells K L:ℝ) := by exact_mod_cast cells_pos K L
  have hh : spare L * (4*L*K:ℝ) ≤ (cells K L:ℝ)/8 := by
    linarith only [ht,mul_le_mul_of_nonneg_right (spare_small L)
      (by positivity : (0:ℝ) ≤ 4*L*K),hp]
  rw [Joint.price,width,div_mul_eq_mul_div,div_le_iff₀ hp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (Real.log_nonneg (x:=(Z:ℝ)) (by exact_mod_cast (show 1 ≤ Z by omega)))]

open Divide (field_lower nonrich)

theorem pivot_sum (ht : 0 ≤ t) (hz : 1 < Z) (hk : 0 < K) (hl : 0 < L)
    (hu : t+width Z L ≤ K*Real.log Z) (hv : 2*(50+2*surplus) ≤ width Z L) :
    2*Joint.price K L ≤ ∑ p ∈ fieldP t (width Z L), 1/(p:ℝ) := by
  have hh : 0 < K*Real.log Z := mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hz))
  apply le_of_mul_le_mul_right _ hh
  have he := field_lower ht (width_pos hz hl) hv
  rw [sum_mul]
  have hh' := sum_le_sum (s:=fieldP t (width Z L)) (fun p hp =>
    mul_le_mul_of_nonneg_left ((inP hp).2.2.2.trans hu)
      (by positivity : (0:ℝ) ≤ 1/(p:ℝ)))
  apply le_trans _ hh'
  rw [show (∑ p ∈ fieldP t (width Z L), 1/(p:ℝ)*Real.log p) =
      (∑ p ∈ fieldP t (width Z L), g p*Real.log p)/2 by
        rw [sum_div]
        apply sum_congr rfl
        intro p _
        unfold g
        ring]
  linarith only [he,price_small hk hl hz]

theorem rich_subset (hh : ∀ p ∈ P, p.Prime ∧ p%4=3 ∧ Z<p)
    (hz : 1 < Z) (hl : 2*Joint.price K L ≤ ∑ p ∈ P, 1/(p:ℝ))
    (he : (∑ p ∈ P, Joint.excess (gauss n) p) < Joint.price K L) :
    ∃ T ⊆ P, (∀ p ∈ T, 2 ≤ (blocked n p).card) ∧ Joint.price K L ≤ ∑ p ∈ T, 1/(p:ℝ) := by
  let T := P.filter (fun p => 2 ≤ (blocked n p).card)
  have ht : T ⊆ P := filter_subset ..
  have hsub : (∑ p ∈ P \ T, 1/(p:ℝ)) ≤ ∑ p ∈ P, Joint.excess (gauss n) p := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=P) (t:=T)) ?_)
    · refine sum_le_sum fun p hp => nonrich (hh p (mem_sdiff.mp hp).1).2.1 ?_
      by_contra! h
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    · intro p hp _
      obtain ⟨hp,h₁,h₂⟩ := hh p hp
      exact Joint.e_nn (gauss_valid hz p n) (mem_ps.mpr ⟨h₂,le_rfl,hp⟩)
  refine ⟨T,ht,fun _ hp => (mem_filter.mp hp).2,?_⟩
  rw [sum_sdiff_eq_sub ht] at hsub
  linarith

theorem many_size (g : Setup n Z Y K L) {T : Finset ℕ}
    (hf : ∀ p ∈ T, Factor n Z p) (ht : Joint.price K L ≤ ∑ p ∈ T, 1/(p:ℝ)) :
    (8*n+1)^498 ≤ T.card^10000 := by
  have hz : 0 < Z := Nat.zero_lt_of_lt g.fine.1
  have hc : 1 ≤ Joint.price K L * Z := le_trans
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) g.cells
  have h₁ : 1 ≤ ∑ p ∈ T, (Z:ℝ)/p := by
    have h := hc.trans (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [sum_mul] at h
    simpa only [one_div,inv_mul_eq_div] using h
  have hT : T.Nonempty := by
    by_contra! hh
    norm_num [hh] at h₁
  let a := T.min' hT
  have hf' := hf a (min'_mem _ _)
  have ha := hf'.prime.pos
  have h₂ : 1 ≤ (T.card:ℝ)*(Z/a:ℝ) := by
    apply h₁.trans
    simpa using sum_le_card_nsmul T (fun p => (Z:ℝ)/p) ((Z:ℝ)/a) (fun p hp =>
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast min'_le _ _ hp))
  have hc' : (a:ℝ) ≤ T.card*Z := by
    rwa [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (a:ℝ)),one_mul] at h₂
  have htc := card_pos.mpr hT
  have hh := Real.log_le_log (by positivity) hc'
  rw [Real.log_mul (by positivity) (by positivity)] at hh
  have he : (↑(8*n+1:ℕ):ℝ)^498 ≤ (T.card:ℝ)^10000 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    have hl := hf'.lo
    have hu := g.logs
    unfold unit at hl hu
    linarith only [hh,hl,hu]
  exact_mod_cast he

end
end A262954.LongLine
