import D128
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

noncomputable def costAt (n i : ℕ) := stock n i - stock n (i+1)

theorem requisite (hd : allowed n D) : 0 < required n (order n+1) D := by
  have ht : (2+((order n:ℝ)+1)*D)*2^(order n+1) < (F n (order n+1):ℝ) := by
    unfold allowed at hd
    exact_mod_cast hd
  have hh := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^(order n+1))).mpr ht
  unfold required
  push_cast
  linarith

theorem total_cost (ha : a n ≤ 1) (hd : allowed n D) :
    (required n (order n+1) D)^2 ≤
      ((active n (order n+1) D).card:ℝ) * ∑ i ∈ active n (order n+1) D, costAt n i := by
  have he (i) : changeAt n i ^ 2 ≤ costAt n i := le_sub_iff_add_le.mpr (decrease n i)
  apply (pow_le_pow_left₀ (requisite hd).le (collect ha _ _) 2).trans
  apply (sq_sum_le_card_mul_sum_sq (s:=active n (order n+1) D) (f:=changeAt n)).trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => he i)) (by positivity)

theorem charging (ha : a n ≤ 1) (hd : allowed n D) :
    (active n (order n+1) D).Nonempty ∧
    (∀ i ∈ active n (order n+1) D, Surge n i D) ∧
    (required n (order n+1) D)^2 ≤
      ((active n (order n+1) D).card:ℝ) * ∑ i ∈ active n (order n+1) D, costAt n i := by
  obtain ⟨i,hi,h⟩ := spike ha hd
  exact ⟨⟨i,active_iff.mpr ⟨by omega,h.jump⟩⟩,
    fun _ hi => of_jump (active_iff.mp hi).2,total_cost ha hd⟩

end A239428.Point
