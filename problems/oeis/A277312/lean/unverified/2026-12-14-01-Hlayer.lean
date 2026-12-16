import Hgrow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def newCost (D b : ℝ) (R m q : ℕ) :=
  cappedWeight D b R m * biased R b (carmichael m) q

lemma gated_one {R j q : ℕ} {D b : ℝ} (hb : 0 < b) :
    (∑ k ∈ dLayer R (j+1) with q ∈ k.primeFactors, cappedWeight D b R k) ≤
      ∑ m ∈ dLayer R j, newCost D b R m q := by
  let S := (dLayer R (j+1)).filter fun k => q ∈ k.primeFactors
  have hi : Set.InjOn (fun k : ℕ => k/q) (S : Set ℕ) := by
    intro a ha b hb h
    have h1 := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (mem_filter.mp ha).2)
    have h2 := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (mem_filter.mp hb).2)
    exact h1.symm.trans ((congrArg (· * q) h).trans h2)
  have hs : S.image (fun k => k/q) ⊆ dLayer R j := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact (layer_drop (mem_filter.mp hk).1 (mem_filter.mp hk).2).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun m => newCost D b R m q) hs ?_)
  · rw [sum_image hi]
    apply sum_le_sum
    intro k hk
    obtain ⟨hk,hq⟩ := mem_filter.mp hk
    obtain ⟨hm,ho,hs'⟩ := layer_drop hk hq
    classical
    have hm' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    have hg := capped_grow (D:=D) (R:=R) hb hm' (Nat.prime_of_mem_primeFactors hq) ho hs'
    rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq)] at hg
  · intro m _ _
    exact mul_nonneg (capped_nn _ _ _ _) (by unfold biased; positivity)

lemma gated_step {R j : ℕ} {D b B : ℝ} (hb : 0 < b)
    (h : ∀ m ∈ divPool R, ∑ q ∈ Nat.primesLE (sizeR R), newCost D b R m q ≤ B * cappedWeight D b R m) :
    ((j+1:ℕ):ℝ) * ∑ k ∈ dLayer R (j+1), cappedWeight D b R k ≤
      B * ∑ k ∈ dLayer R j, cappedWeight D b R k := by
  let P := Nat.primesLE (sizeR R)
  have he (k : ℕ) (hk : k ∈ dLayer R (j+1)) :
      ((j+1:ℕ):ℝ) * cappedWeight D b R k =
        ∑ q ∈ P, if q ∈ k.primeFactors then cappedWeight D b R k else 0 := by
    have hs := factor_sub (mem_filter.mp hk).1
    have hh : P.filter (· ∈ k.primeFactors) = k.primeFactors := by
      ext q
      exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)
    rw [← sum_filter,hh,sum_const,nsmul_eq_mul,(mem_filter.mp hk).2]
  rw [mul_sum,sum_congr rfl he,sum_comm]
  refine le_trans (sum_le_sum (g:=fun q => ∑ m ∈ dLayer R j, newCost D b R m q) fun q _ => ?_) ?_
  · rw [← sum_filter]
    exact gated_one (D:=D) (R:=R) (j:=j) (q:=q) hb
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun m hm => h m (mem_filter.mp hm).1

lemma gated_bound {R : ℕ} {D b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (h : ∀ m ∈ divPool R, ∑ q ∈ Nat.primesLE (sizeR R), newCost D b R m q ≤ B * cappedWeight D b R m)
    (j : ℕ) : ∑ k ∈ dLayer R j, cappedWeight D b R k ≤ B^j / j.factorial := by
  classical
  induction j with
  | zero =>
    have hs : dLayer R 0 ⊆ {1} := by
      intro k hk
      obtain ⟨h0,hk⟩ := mem_filter.mp hk
      have hx := (mem_Icc.mp (mem_filter.mp h0).1).1
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp (card_eq_zero.mp hk)).resolve_left
        (by omega))
    have h1 : carmichael 1 = 1 := le_antisymm (lam_le_self (by decide)) (lam_pos (by decide))
    refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => capped_nn D b R i)).trans ?_
    rw [sum_singleton,cappedWeight]
    split <;> simp [factorWeight,h1,tilt]
  | succ i ih =>
    apply le_of_mul_le_mul_left _ (show 0 < ((i+1:ℕ):ℝ) by positivity)
    refine (gated_step hb h).trans ((mul_le_mul_of_nonneg_left ih hB).trans_eq ?_)
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
    have hf := Nat.factorial_pos i
    field_simp

lemma gated_all {R : ℕ} {D b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (h : ∀ m ∈ divPool R, ∑ q ∈ Nat.primesLE (sizeR R), newCost D b R m q ≤ B * cappedWeight D b R m) :
    ∑ k ∈ divPool R, cappedWeight D b R k ≤ Real.exp B := by
  let n := (Nat.primesLE (sizeR R)).card + 1
  have hx : ∀ k ∈ divPool R, k.primeFactors.card ∈ range n :=
    fun k hk => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (factor_sub hk)))
  rw [← sum_fiberwise_of_maps_to (g:=fun k : ℕ => k.primeFactors.card) hx]
  exact (sum_le_sum fun j _ => gated_bound hb hB h j).trans (Real.sum_le_exp_of_nonneg hB n)
#print axioms gated_all

end OMA.A277312
