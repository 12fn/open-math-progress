import R5bs
open OMA.S_oeis_a262954
namespace A262954
namespace Plenty
open Finset DivSum Local
open Arc (part below midpoint midpoint_low mid_pair pair_sigma cut segment below_exact)
open scoped Classical
noncomputable section
variable {n H K D E X Y x : ℕ}

theorem at_zero (hx : x^4 < n) (ht : (atX n x).ncard = 0) :
    below (res n x) = 0 := by
  have hl : ¬∃ y, P n x y := fun h =>
    (Set.ncard_pos (atX_fin n x) |>.mpr h).ne' ht
  have h₁ : sigma 2 (res n x) = 0 := by by_contra he; exact hl (of_sigma hx he)
  have h₂ : midpoint (res n x) = 0 := by by_contra he; exact hl (mid_pair hx he)
  have hm := pair_sigma (show res n x%8 = 1 by unfold res; omega)
  rw [h₁,Int.cast_zero,h₂] at hm
  linarith only [hm]

theorem at_bound (hx : x^4 < n) :
    below (res n x) ≤ 5*((atX n x).ncard:ℝ) := by
  by_cases ht : (atX n x).ncard = 0
  · simp only [at_zero hx ht,ht,Nat.cast_zero,mul_zero,le_refl]
  have hp := atX_lower hx
  have h₁ := sigma_nonneg (Or.inl rfl) (show res n x%2 = 1 by unfold res; omega)
  have he : (sigma 2 (res n x):ℝ) ≤ 8*((atX n x).ncard:ℝ) := by
    exact_mod_cast (show sigma 2 (res n x) ≤ 8*((atX n x).ncard:ℤ) by split at hp <;> omega)
  have hh : (1:ℝ) ≤ (atX n x).ncard := by exact_mod_cast (Nat.pos_of_ne_zero ht)
  linarith only [he,hh,midpoint_low (res n x),pair_sigma
    (show res n x%8 = 1 by unfold res; omega)]

theorem full (hh : H^4 ≤ n) (hd : (8*n).sqrt ≤ D) :
    part H n (Icc 1 D) ≤ 5*(a n:ℝ) := by
  have hx (x : ℕ) (h : x ∈ range H) : x^4 < n :=
    lt_of_lt_of_le (Nat.pow_lt_pow_left (mem_range.mp h) (by decide)) hh
  have hq (x : ℕ) : cut n x ≤ D := (Nat.sqrt_le_sqrt (by omega : 8*(n-x^4) ≤ 8*n)).trans hd
  rw [part,sum_comm]
  have he := sum_le_sum (fun x h => at_bound (hx x h))
  rw [← mul_sum,sum_congr rfl (fun x h => below_exact (hx x h) (hq x))] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast sum_atX n (range H)) (by norm_num))


open Arc (small_pos)
theorem tail_bound {H n E Y D : ℕ} {T : Finset ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (ht : T ⊆ Icc 1 Y) (hb : (1:ℚ) ≤ E * ∑ q ∈ T, b n q)
    (hs : 32*E*Y^2 ≤ H) (hy : 1 ≤ Y) (hd : (8*n).sqrt ≤ D) (hf : 40*E*a n ≤ H) :
    8*(E:ℝ)*part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  have h₀ : 0 < E := by by_contra! h; simp [show E=0 by omega] at hb; norm_num at hb
  have he : 32*E ≤ H := (Nat.le_mul_of_pos_right _ (pow_pos hy 2)).trans hs
  have hg : Y ≤ D := by
    have h₁ : Y^2 ≤ H := (Nat.le_mul_of_pos_left _ (by positivity)).trans hs
    apply le_trans _ hd
    rw [Nat.le_sqrt']
    have h₂ := Nat.le_self_pow (by decide : 4 ≠ 0) H
    omega
  have hq : part H n (Icc 1 D \ T) + part H n T = part H n (Icc 1 D) :=
    sum_sdiff (ht.trans (Icc_subset_Icc_right hg))
  have hp := full hn hd
  have h₁ := small_pos hn hH ht hb hs
  have h₂ : 40*(E:ℝ)*(a n:ℝ) ≤ H := by exact_mod_cast hf
  rw [← hq] at hp
  linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) E)]

theorem thin_tail (j : ℕ) :
    ∃ T : Finset ℕ, Icc 1 (Sift.cutoff j) ⊆ T ∧ T ⊆ Icc 1 ((Sift.cutoff j)^65260) ∧
      ∀ n H D : ℕ, H^4 ≤ n → 32*2^(120*j+1)*((Sift.cutoff j)^65260)^2 ≤ H →
        (8*n).sqrt ≤ D → 40*2^(120*j+1)*a n ≤ H →
        8*(2:ℝ)^(120*j+1)*part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  obtain ⟨T,hT,ht,hb⟩ := short_positive j
  refine ⟨T,hT,ht,?_⟩
  intro n H D hn hs hd hf
  have hy : 1 ≤ (Sift.cutoff j)^65260 := Nat.one_le_pow _ _ (Sift.cutoff_le j).le
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hs
  have h := tail_bound (E := 2^(120*j+1)) hn hH ht (by push_cast; exact hb n) hs hy hd hf
  push_cast at h
  exact h

end
end Plenty


end A262954
