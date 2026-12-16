import Four
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 6000
set_option maxRecDepth 6000

open Fine (thin rad rad_pp push constant)
lemma prime_thick {p : ℕ} (hp : p.Prime) : ¬thin p := by
  have h := rad_pp hp 0
  rw [pow_one] at h
  rw [thin,h,not_lt]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ p by exact_mod_cast hp.pos) (show (99/100:ℝ) ≤ 1 by norm_num)

lemma order_bound {j : ℕ} (_hj : 40 ≤ j) (_hj' : j < 384) :
    (j+1)*order j ≤ 1824 ∧ Even (order j) := by
  rw [order]
  constructor
  · rw [mul_left_comm]
    have := Nat.mul_div_le 912 (j+1)
    omega
  · exact even_two_mul _

lemma saving {j t : ℕ} (ht : 0 < t) (ha : active j) :
    (t:ℝ)^744 ≤ push (t^j)^order j := by
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  rw [push,Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast (t:ℝ) 744]
  apply Real.rpow_le_rpow_of_exponent_le h1
  have h : (1550:ℝ) ≤ j*(order j:ℝ) := by exact_mod_cast (show 1550 ≤ j*order j from ha)
  push_cast;linarith

open scoped Classical in
def critical (t j : ℕ) := (range (t^1825)).filter fun n =>
    active j ∧ (∑ p ∈ panel t j, coeffMean n p) < -(1/100000000:ℝ)

lemma critical_bound {j : ℕ} (hj : j ∈ Ico 40 384) :
    ∀ᶠ t : ℕ in atTop, (critical t j).card ≤ t^1082 := by
  classical
  let r : ℝ := 1/100000000
  have hr : 0 < r := by unfold r;norm_num
  have h1 : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,h1.eventually (eventually_ge_atTop
      (18*constant (order j)/r^order j))] with t ht hC
  by_cases ha : active j
  swap
  · simp [critical,ha]
  have hv : panel t j ⊆ Icc (t^j) (t^(j+1)) :=
    fun p h => mem_Icc.mpr ⟨(panel_spec h).1.le,(panel_spec h).2.1⟩
  have h2 := order_bound (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  have h3 : (t^(j+1))^order j ≤ t^1825 := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right ht (h2.1.trans (by decide))
  have h4 := Fourier.even_rare (pow_pos ht _) hv
    (fun p h => prime_thick (panel_spec h).2.2.1) h2.2 (pow_pos ht _) h3
    (show critical t j ⊆ range (t^1825) from filter_subset ..) hr.le
    (fun n h => by
      have hh := (mem_filter.mp h).2.2
      unfold r
      linarith [neg_le_abs (∑ p ∈ panel t j, coeffMean n p)])
  rw [Nat.cast_pow,le_div_iff₀ (by unfold push;positivity)] at h4
  have h5 := (mul_le_mul_of_nonneg_left (saving ht ha) (by positivity :
    0 ≤ ((critical t j).card:ℝ)*r^order j)).trans h4
  rw [div_le_iff₀ (by positivity)] at hC
  rw [←Nat.cast_le (α := ℝ),Nat.cast_pow]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r^order j*(t:ℝ)^744)
  rw [←mul_assoc]
  apply h5.trans
  convert mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (t:ℝ)^1825) using 1 <;> ring


def storm (t : ℕ) := (Ico 40 384).biUnion (critical t)

lemma local_cover : ∀ᶠ t : ℕ in atTop, (storm t).card ≤ 344*t^1082 ∧
    ∀ n, range_for n t → ¬Four n → n ∈ storm t := by
  have h : ∀ᶠ t : ℕ in atTop, ∀ j ∈ Ico 40 384, (critical t j).card ≤ t^1082 :=
    (Filter.eventually_all_finset _).mpr (fun _ hj => critical_bound hj)
  filter_upwards [h,four_criterion] with t ht hf
  constructor
  · apply card_biUnion_le.trans
    exact (sum_le_card_nsmul _ _ _ ht).trans (by rw [smul_eq_mul];simp only [Nat.card_Ico]; norm_num)
  · intro n hn he
    have hq : ¬quiet t n := fun hq => he (hf n hn hq)
    unfold quiet at hq
    push Not at hq
    obtain ⟨j,hj,ha,hj'⟩ := hq
    unfold storm
    rw [mem_biUnion]
    refine ⟨j,hj,?_⟩
    unfold critical
    rw [mem_filter,mem_range]
    exact ⟨by have := hn.2;omega,ha,hj'⟩


lemma choose_cap (N : ℕ) (hN : 0 < N) :
    ∃ u : ℕ, 0 < u ∧ u^1824 ≤ N ∧ ∀ t : ℕ, t^1824 ≤ N → t ≤ u := by
  let s := (range (N+1)).filter (fun t => t^1824 ≤ N)
  have hm : ∀ t : ℕ, t^1824 ≤ N → t ∈ s := by
    intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow
      (by decide) t).trans ht)),ht⟩
  have h := hm 1 (by simpa)
  have hn : s.Nonempty := ⟨_,h⟩
  exact ⟨s.max' hn,le_max' _ _ h,(mem_filter.mp (s.max'_mem hn)).2,
    fun t ht => le_max' _ _ (hm t ht)⟩


theorem four_rare : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ,
    (∀ n ∈ E, n ≤ N) → (∀ n ∈ E, ¬Four n) → E.card^5 ≤ C*N^3 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp local_cover
  obtain ⟨b,hb⟩ := eventually_atTop.mp (covering k)
  refine ⟨(b+688)^5,?_⟩
  intro N hN E hE he
  obtain ⟨u,hu,hu',hum⟩ := choose_cap N hN
  have hs : E ⊆ range b ∪ (Icc k u).biUnion storm := by
    intro n hn
    rw [mem_union,mem_range,mem_biUnion]
    by_cases hl : n < b
    · exact .inl hl
    obtain ⟨t,ht,ht'⟩ := hb n (le_of_not_gt hl)
    have h : t^1824 ≤ extent t ^4 := by
      rw [extent,mul_pow,←pow_mul]
      exact Nat.le_mul_of_pos_left _ (by decide : 0 < 5^4)
    exact .inr ⟨t,mem_Icc.mpr ⟨ht,hum t (h.trans (ht'.1.le.trans (hE n hn)))⟩,
      (hk t ht).2 n ht' (he n hn)⟩
  have hg : ((Icc k u).biUnion storm).card ≤ (2*u)*(344*u^1082) := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (344*u^1082) ?_).trans
    · rw [smul_eq_mul,Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)
    · intro t ht
      obtain ⟨h1,h2⟩ := mem_Icc.mp ht
      exact (hk t h1).1.trans (by gcongr)
  have hc : E.card ≤ (b+688)*u^1083 := by
    apply (card_le_card hs).trans
    apply (card_union_le ..).trans
    rw [card_range]
    apply (Nat.add_le_add (Nat.le_mul_of_pos_right b (pow_pos hu 1083)) hg).trans
    exact le_of_eq (by ring)
  apply (Nat.pow_le_pow_left hc 5).trans
  rw [mul_pow,←pow_mul]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_le_pow_left hu' 3)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right hu (by decide)

#print axioms four_rare

end
end A270706.Grid
