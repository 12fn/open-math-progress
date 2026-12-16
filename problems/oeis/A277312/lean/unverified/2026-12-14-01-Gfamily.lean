import Ggrow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open scoped Classical in
noncomputable def divPool (R : ℕ) :=
  (Icc 1 (sizeR R)).filter fun m => ∃ Y ≤ sizeR R, ∃ k, Ordinary R Y k ∧ m ∣ k

noncomputable def dLayer (R j : ℕ) := (divPool R).filter fun k => k.primeFactors.card = j

lemma mem_divPool {R m : ℕ} :
    m ∈ divPool R ↔ ∃ Y ≤ sizeR R, ∃ k, Ordinary R Y k ∧ m ∣ k := by
  classical
  rw [divPool,mem_filter,and_iff_right_iff_imp]
  rintro ⟨Y,hy,k,hk,hd⟩
  have he := Nat.pos_of_ne_zero hk.hs.ne_zero
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd he,(Nat.le_of_dvd he hd).trans (hk.hy.trans hy)⟩

lemma factor_sub {R k : ℕ} (hk : k ∈ divPool R) :
    k.primeFactors ⊆ Nat.primesLE (sizeR R) := by
  intro q hq
  classical
  have he := mem_Icc.mp (mem_filter.mp hk).1
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd he.1 (Nat.dvd_of_mem_primeFactors hq)).trans he.2,
    Nat.prime_of_mem_primeFactors hq⟩

lemma layer_drop {R j k q : ℕ} (hk : k ∈ dLayer R (j+1)) (hq : q ∈ k.primeFactors) :
    k / q ∈ dLayer R j ∧ q ≠ 2 ∧ Squarefree (k/q*q) := by
  obtain ⟨h0,hj⟩ := mem_filter.mp hk
  obtain ⟨Y,hy,b,ho,hd⟩ := mem_divPool.mp h0
  have hdq := Nat.dvd_of_mem_primeFactors hq
  have hm := (Nat.div_dvd_of_dvd hdq).trans hd
  have hs := ho.hs.squarefree_of_dvd hd
  have he := Nat.div_mul_cancel hdq
  have hs' : Squarefree (k/q*q) := by rwa [he]
  refine ⟨mem_filter.mpr ⟨mem_divPool.mpr ⟨Y,hy,b,ho,hm⟩,?_⟩,ho.odd_of_dvd (hdq.trans hd),hs'⟩
  have hp := Nat.prime_of_mem_primeFactors hq
  have hm0 := (ho.hs.squarefree_of_dvd hm).ne_zero
  have hc := Nat.coprime_of_squarefree_mul hs'
  rw [← he,Nat.primeFactors_mul hm0 hp.ne_zero,card_union_of_disjoint hc.disjoint_primeFactors,
    hp.primeFactors,card_singleton] at hj
  exact Nat.succ.inj hj

noncomputable def extendCost (t : ℝ) (m q : ℕ) :=
  2 * factorWeight t m * (1/(q:ℝ) * tilt t ((q-1).gcd (carmichael m)))

lemma layer_one {R j q : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    (∑ k ∈ dLayer R (j+1) with q ∈ k.primeFactors, factorWeight t k) ≤
      ∑ m ∈ dLayer R j, extendCost t m q := by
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
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun m => extendCost t m q) hs ?_)
  · rw [sum_image hi]
    apply sum_le_sum
    intro k hk
    obtain ⟨hk,hq⟩ := mem_filter.mp hk
    obtain ⟨hm,ho,hs'⟩ := layer_drop hk hq
    classical
    have hm' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    have hg := factor_grow ht ht' hm' (Nat.prime_of_mem_primeFactors hq) ho hs'
    rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq)] at hg
  · intro m _ _
    exact mul_nonneg (mul_nonneg (by norm_num) (factorWeight_nn t m))
      (mul_nonneg (by positivity) (Real.exp_pos _).le)
#print axioms layer_one

end OMA.A277312
