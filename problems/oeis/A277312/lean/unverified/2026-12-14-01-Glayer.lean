import Gfamily
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma layer_step {R j : ℕ} {t B : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10)
    (h : ∀ m ∈ divPool R, ∑ q ∈ Nat.primesLE (sizeR R), extendCost t m q ≤ B * factorWeight t m) :
    ((j+1:ℕ):ℝ) * ∑ k ∈ dLayer R (j+1), factorWeight t k ≤
      B * ∑ k ∈ dLayer R j, factorWeight t k := by
  let P := Nat.primesLE (sizeR R)
  have he (k : ℕ) (hk : k ∈ dLayer R (j+1)) :
      ((j+1:ℕ):ℝ) * factorWeight t k =
        ∑ q ∈ P, if q ∈ k.primeFactors then factorWeight t k else 0 := by
    have hs := factor_sub (mem_filter.mp hk).1
    have hh : P.filter (· ∈ k.primeFactors) = k.primeFactors := by
      ext q
      exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)
    rw [← sum_filter,hh,sum_const,nsmul_eq_mul,(mem_filter.mp hk).2]
  rw [mul_sum,sum_congr rfl he,sum_comm]
  refine le_trans (sum_le_sum (g:=fun q => ∑ m ∈ dLayer R j, extendCost t m q) fun q _ => ?_) ?_
  · rw [← sum_filter]
    exact layer_one (R:=R) (j:=j) (q:=q) ht ht'
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun m hm => h m (mem_filter.mp hm).1

lemma layer_bound {R : ℕ} {t B : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) (hB : 0 ≤ B)
    (h : ∀ m ∈ divPool R, ∑ q ∈ Nat.primesLE (sizeR R), extendCost t m q ≤ B * factorWeight t m)
    (j : ℕ) : ∑ k ∈ dLayer R j, factorWeight t k ≤ B^j / j.factorial := by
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
    refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => factorWeight_nn t i)).trans_eq ?_
    simp [factorWeight,h1,tilt]
  | succ i ih =>
    apply le_of_mul_le_mul_left _ (show 0 < ((i+1:ℕ):ℝ) by positivity)
    refine (layer_step ht ht' h).trans ((mul_le_mul_of_nonneg_left ih hB).trans_eq ?_)
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
    have hf := Nat.factorial_pos i
    field_simp

lemma all_layers {R : ℕ} {t B : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) (hB : 0 ≤ B)
    (h : ∀ m ∈ divPool R, ∑ q ∈ Nat.primesLE (sizeR R), extendCost t m q ≤ B * factorWeight t m) :
    ∑ k ∈ divPool R, factorWeight t k ≤ Real.exp B := by
  let n := (Nat.primesLE (sizeR R)).card + 1
  have hx : ∀ k ∈ divPool R, k.primeFactors.card ∈ range n :=
    fun k hk => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (factor_sub hk)))
  rw [← sum_fiberwise_of_maps_to (g:=fun k : ℕ => k.primeFactors.card) hx]
  exact (sum_le_sum fun j _ => layer_bound ht ht' hB h j).trans (Real.sum_le_exp_of_nonneg hB n)
#print axioms all_layers

end OMA.A277312
