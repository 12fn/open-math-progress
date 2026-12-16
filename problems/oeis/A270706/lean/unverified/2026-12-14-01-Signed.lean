import Transfer
namespace A270706.Fourier
open Finset
open A270706.Moment (avg box mem_box simple simple_cycle)
open A270706.Fine (constant thin tensor simple_ave moment_bound push)
noncomputable section
theorem one_side {B H N : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q)
    (k : ℕ) (hN : 0 < N) (hH : H^(k*2) ≤ N)
    {E : Finset ℕ} (he : E ⊆ range N)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ E, r^k ≤ |(∑ q ∈ v, coeffMean n q)^k|)
    (habs : (∑ n ∈ E, |(∑ q ∈ v, coeffMean n q)^k|) = |∑ n ∈ E, (∑ q ∈ v, coeffMean n q)^k|) :
    (E.card:ℝ)*r^(k*2) ≤ 9*N * constant (k*2) / push B^(k*2) := by
  rw [pow_mul] at hH
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm (max H (H^k))
  have h1 := transfer hN hH hm (fun i hi => hd i (Icc_subset_Icc le_rfl (le_max_right ..) hi))
    he (f := fun n => (∑ q ∈ v, coeffMean n q)^k) (band_pow hB hv _)
  simp_rw [←pow_mul] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (moment_full hB hm (fun i hi => hd i (Icc_subset_Icc le_rfl (le_max_left ..) hi))
      hv ht _) (by positivity))
  have h3 : (E.card:ℝ)*r^k ≤ |∑ n ∈ E, (∑ q ∈ v, coeffMean n q)^k| := by
    rw [←habs,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum h
  by_cases hz : E.card = 0
  · rw [hz,Nat.cast_zero,zero_mul]
    unfold constant push
    positivity
  apply le_of_mul_le_mul_right _ (show 0 < (E.card:ℝ) by positivity)
  have hp := pow_le_pow_left₀ (by positivity) h3 2
  rw [sq_abs] at hp
  replace hp := hp.trans h2
  rw [mul_pow,←pow_mul] at hp
  convert hp using 1 <;> ring


theorem even_rare {B H s N : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q)
    (hs : Even s) (hN : 0 < N) (hH : H^s ≤ N)
    {E : Finset ℕ} (he : E ⊆ range N) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ E, r ≤ |∑ q ∈ v, coeffMean n q|) :
    (E.card:ℝ)*r^s ≤ 18*N * constant s / push B^s := by
  obtain ⟨k,hk⟩ := hs
  rw [←mul_two] at hk
  subst s
  let f (n : ℕ) := (∑ q ∈ v, coeffMean n q)^k
  let a := E.filter (fun n => 0 ≤ f n)
  let b := E.filter (fun n => ¬0 ≤ f n)
  have ha (n) (hn : n ∈ a) : 0 ≤ f n := (mem_filter.mp hn).2
  have hb (n) (hn : n ∈ b) : f n ≤ 0 := le_of_not_ge (mem_filter.mp hn).2
  have hh (n) (hn : n ∈ E) : r^k ≤ |f n| := by
    rw [show f n = _ from rfl,abs_pow]
    exact pow_le_pow_left₀ hr (h n hn) _
  have ha' : (∑ n ∈ a, |f n|) = |∑ n ∈ a, f n| := by
    rw [abs_of_nonneg (sum_nonneg ha)]
    exact sum_congr rfl fun n hn => abs_of_nonneg (ha n hn)
  have hb' : (∑ n ∈ b, |f n|) = |∑ n ∈ b, f n| := by
    rw [abs_of_nonpos (sum_nonpos hb),←sum_neg_distrib]
    exact sum_congr rfl fun n hn => abs_of_nonpos (hb n hn)
  have ha1 := one_side hB hv ht k hN hH (E := a) ((filter_subset ..).trans he)
    hr (fun n hn => hh n (mem_filter.mp hn).1) ha'
  have hb1 := one_side hB hv ht k hN hH (E := b) ((filter_subset ..).trans he)
    hr (fun n hn => hh n (mem_filter.mp hn).1) hb'
  have hc : a.card + b.card = E.card := card_filter_add_card_filter_not ..
  rw [←hc,Nat.cast_add,add_mul]
  exact (add_le_add ha1 hb1).trans_eq (by ring)

end
end A270706.Fourier
