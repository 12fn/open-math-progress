import Bundle2
namespace A239428.Fan
open OMA.S_oeis_a239428 A239428.Ramp
open Finset Filter
open Triple (order order_tends count)

theorem largest {n d : ℕ} (hd : 0 < d) :
    ∃ i ∈ Icc 1 d, cost n d ≤ d^2*(thin (n-i) d).card := by
  obtain ⟨i,hi,he⟩ := exists_max_image (Icc 1 d) (fun j => (thin (n-j) d).card)
    ⟨d,mem_Icc.mpr ⟨hd,le_rfl⟩⟩
  have ht (j) (hj : j ∈ Icc 1 d) :
      (d+1-j)*(thin (n-j) d).card ≤ d*(thin (n-i) d).card :=
    Nat.mul_le_mul (by have := mem_Icc.mp hj;omega) (he j hj)
  refine ⟨i,hi,(sum_le_sum ht).trans ?_⟩
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_assoc,sq]

theorem small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d^4 ≤ order n →
      A * (order n:ℝ)^2 * cost n d ≤ n := by
  filter_upwards [Valley.scaled_thin ha,order_tends.eventually
    (eventually_ge_atTop 1600)] with n h hk
  intro d hd
  rcases Nat.eq_zero_or_pos d with he|he
  · simp [he,cost,weighted]
  obtain ⟨i,hi,h₁⟩ := largest (n := n) he
  have ht := Triple.radius_le hd
  have hv := (Nat.pow_le_pow_right he (by decide : 2 ≤ 4)).trans hd
  have hn := (Four.canonical hk ht).2
  have hi' := mem_Icc.mp hi
  have h₂ := h (d^2) d (n-i) hv ht (by
    rw [← pow_succ,← pow_mul,mul_comm 3 4,pow_mul]
    exact Nat.pow_le_pow_left hd _) (by omega) (by omega)
  rw [mul_assoc,Nat.cast_pow] at h₂
  exact le_trans (mul_le_mul_of_nonneg_left
    (show (cost n d:ℝ) ≤ (d:ℝ)^2*(thin (n-i) d).card by exact_mod_cast h₁) (by positivity)) h₂

theorem approx {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ d : ℕ, d^4 ≤ order n →
      A * (order n:ℝ)^2 * |count (n-d) - profile n d| ≤ n := by
  filter_upwards [small ha,Triple.plain_small ha,order_tends.eventually
    (eventually_ge_atTop 1600)] with n h hp hk
  intro he d hd
  have hd' := Triple.radius_le hd
  have h₁ : d ≤ n := hd'.trans (Nat.log_le_self _ _)
  rcases le_total (count (n-d)) (profile n d) with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    have ht : (profile n d:ℝ) ≤ count (n-d)+cost n d := by unfold count;exact_mod_cast lower h₁
    exact (mul_le_mul_of_nonneg_left (by linarith : -(count (n-d)-profile n d) ≤ cost n d)
      (by positivity)).trans (h d hd)
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    have ht := upper h₁
    have hs : (ordered (n-d)).card ≤ (d+1)*2 + profile n d :=
      ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ordered_small he)) _)
    have hu : count (n-d) ≤ ((d:ℝ)+1)*2 + profile n d := by unfold count;exact_mod_cast hs
    have hr := Triple.deep_enough hk
    unfold Triple.large at hr
    have hv : (d:ℝ) ≤ Triple.depth (order n) := by exact_mod_cast (show d ≤ Triple.depth (order n) by omega)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hp d hd)
    linarith
end A239428.Fan
