import Ocap
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma normalized_transfer (f : ℕ → ℕ → ℝ) (hf : ∀ R q, 0 ≤ f R q) (hg : ∀ R q, f R q ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      t * ∑ q ∈ k.primeFactors, f R q ≤
      (t+t^2)*(∑ q ∈ Nat.primesLE (sizeR R), f R q / q) + 10*Real.log R + 1 := by
  let g := fun R q => t*f R q
  have hx (R q : ℕ) : g R q ≤ t := mul_le_of_le_one_right ht.le (hg _ _)
  apply (additive_regular g (fun R q => (hx R q).trans ht')).imp_all
  intro R p _ _ h k hk he
  rw [mul_sum]
  refine (h k hk he).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [drift,mul_sum]
  refine sum_le_sum fun q _ => ?_
  have h0 : 0 ≤ g R q := mul_nonneg ht.le (hf _ _)
  have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (x:=g R q) (by rw [abs_of_nonneg h0]; exact (hx R q).trans ht'))).2
  have h2 := mul_le_mul_of_nonneg_right (hx R q) h0
  rw [← one_div,← sub_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold g at *
  linarith only [h1,h2]

open scoped Classical in
noncomputable def rareShift (t : ℝ) (q : ℕ) := if tameShift t 0 q then (0:ℝ) else 1

lemma rareShift_bounds (t : ℝ) (q : ℕ) : 0 ≤ rareShift t q ∧ rareShift t q ≤ 1 := by
  unfold rareShift; split <;> norm_num

lemma rare_shift_normal {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    ∃ C : ℝ, Regular fun _ p => ∀ k < p^2, k - carmichael k = p →
      ∑ q ∈ k.primeFactors, rareShift t q ≤ C + 10*Real.log (scale p) := by
  classical
  let S := fun R => mass (omitted (tameShift t) R)
  have h : Summable S := tame_summable ht ht'
  refine ⟨2 * (∑' R, S R) + 1,?_⟩
  have hb (X : ℕ) : ∑ q ∈ Nat.primesLE X, rareShift t q / q ≤ ∑' R, S R := by
    let A := (Nat.primesLE X).filter fun q => ¬ tameShift t 0 q
    have he : (∑ q ∈ Nat.primesLE X, rareShift t q / q) = mass A := by
      simp only [mass,A,sum_filter,rareShift,ite_div,zero_div,ite_not]
    rw [he,mass,← sum_fiberwise_of_maps_to (g:=scale) (t:=A.image scale)
      (fun _ h => mem_image_of_mem _ h)]
    refine le_trans ?_ (h.sum_le_tsum (A.image scale) (fun _ _ => mass_nonneg _))
    apply sum_le_sum
    intro R _
    apply mass_mono
    intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    obtain ⟨hp,hh⟩ := mem_filter.mp hq
    subst R
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by have := scale_le q; omega,
      (Nat.mem_primesLE.mp hp).2⟩,rfl,hh⟩
  apply (normalized_transfer (fun _ => rareShift t)
    (fun _ q => (rareShift_bounds _ _).1) (fun _ q => (rareShift_bounds _ _).2)
    one_pos le_rfl).imp_all
  intro R p _ hs h k hk he
  rw [hs]
  linarith only [hb (sizeR R),h k hk he]
#print axioms rare_shift_normal
end OMA.A277312
