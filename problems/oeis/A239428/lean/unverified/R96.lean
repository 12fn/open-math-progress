import R95
namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Filter Finset Topology
open Real (log)

theorem pnt_lower :
    ∀ᶠ n : ℕ in atTop, n ≤ 4*intervalCount n * order n := by
  have hl := Short.interval_rate (k := 1) (by decide)
  unfold Short.rate at hl
  simp only [one_mul,pow_one,Nat.cast_one] at hl
  filter_upwards [hl.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    eventually_gt_atTop 0,order_tends.eventually (eventually_ge_atTop 1)] with n hh hn hk
  rw [lt_div_iff₀ (by positivity : (0:ℝ)<n)] at hh
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have he := Real.log_le_log (by positivity : (0:ℝ)<n)
    (show (n:ℝ) ≤ (2:ℝ)^(order n+1) by exact_mod_cast ht.le)
  rw [Real.log_pow] at he
  have hm : (1:ℝ) ≤ order n := by exact_mod_cast hk
  rw [Nat.cast_add_one] at he
  have hg : log n ≤ 2*(order n:ℝ) := by
    linarith only [he,hm,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (by positivity : (0:ℝ) ≤ order n + 1)]
  have : (n:ℝ) ≤ 4*(intervalCount n:ℝ)*order n := by
    linarith only [hh,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) (intervalCount n))]
  exact_mod_cast this

theorem first_size :
    ∀ᶠ n : ℕ in atTop, n ≤ 4*intervalCount n * order n ∧ n ≤ (intervalCount n)^2 := by
  filter_upwards [pnt_lower,order_tends.eventually Translates.rank_small,
    order_tends.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hn hr hk hu
  have h₀ := Translates.size_lower hu hr
  have ht := Translates.rank_pos (order n)
  have h₁ : 16*(order n)^2 ≤ n := by
    apply le_trans _ h₀
    have := Nat.pow_le_pow_right hk (by decide : 2 ≤ 4)
    nlinarith
  refine ⟨hn,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hu
  linarith only [Nat.pow_le_pow_left hn 2,Nat.mul_le_mul_right (intervalCount n ^ 2) h₁]

theorem distance :
    ∃ D : ℕ, ∀ n k g : ℕ, 1600 ≤ order g → k ≤ n/2 →
      intervalCount (n-k) + g ≤ intervalCount n → order g*g ≤ D*k := by
  obtain ⟨D,hD⟩ := uniform
  refine ⟨D,?_⟩
  intro n k g hg hk hh
  have he := interval_le_add (n-k) k
  rw [Nat.sub_add_cancel (by omega)] at he
  have h₀ : g ≤ k := by omega
  have ho : order g ≤ order k := Nat.log_mono_right h₀
  have hv := hD k (2*(n-k)) (hg.trans ho) (by omega)
  have ht := counting (2*(n-k)) k
  rw [show 2*(n-k)+2*k=2*n by omega] at ht
  have hm := Nat.monotone_primeCounting (Nat.sub_le n k)
  have h₁ := Nat.monotone_primeCounting (show n ≤ 2*n by omega)
  unfold intervalCount at hh
  exact (Nat.mul_le_mul ho (by omega : g ≤ (sieveSet (2*(n-k)) k).card)).trans hv
end A239428.Search
