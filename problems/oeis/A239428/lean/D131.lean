import D130
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

noncomputable def variation (n j : ℕ) := ∑ i ∈ range j, max (changeAt n i) 0

theorem must_vary (ha : a n ≤ 1) (j : ℕ) :
    (F n j:ℝ)/2^j ≤ 2+variation n j := by
  have he : ∑ i ∈ range j, changeAt n i ≤ variation n j :=
    sum_le_sum fun _ _ => le_max_left .. 
  have ho : ((ordered n).card:ℝ) ≤ 2 := by exact_mod_cast ordered_small ha
  linarith only [total_change n j,he,ho]

theorem near_total (hn : 8389969 < n) (ha : a n ≤ 1) :
    99*((F n (order n+1):ℝ)/2^(order n+1)) < 100*variation n (order n+1) := by
  have ht := requisite (allow_twelve hn)
  unfold required at ht
  push_cast at ht
  have hm : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
  have hm' : (23:ℝ) ≤ order n := by exact_mod_cast hm
  linarith only [ht,hm',must_vary ha (order n+1)]

theorem via_variation (h : ∀ n > 8389969, Previous n → Tests n → Fork n → Charges n →
    100*variation n (order n+1) ≤ 99*((F n (order n+1):ℝ)/2^(order n+1))) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply remaining
  intro n hn hp ht hf hc
  by_contra! ha
  exact (near_total hn ha).not_ge (h n hn hp ht hf hc)

end A239428.Point
