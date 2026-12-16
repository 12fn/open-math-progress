import V4
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

theorem Strip.initial (g : Strip n r p a m) (hw : (2*r^12)^4 ≤ n) (hy : Ready Y r) :
    100000*r^2 ≤ (sift n p r (line a m (r^3))).card := by
  have hh : Real.exp (2.09*Real.log r) ≤ (↑(r^3:ℕ):ℝ) := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by have := hy.pos; positivity),
      Real.log_exp,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith only [log_huge hy.log]
  let L := binary _ g.bounds
  have hl := tally_lower L hy hh (k:=1) (fun _ _ => Nat.coprime_one_right _)
    (H:=r^3) (by simp) 0
  have hb : 1 ≤ density L r * B r := by
    rw [← density_norm L r,mul_assoc]
    exact mul_le_of_le_one_left (mul_pos (Linear.density_pos ..) (B_pos _)).le (norm_le ..)
  rw [g.screened hw,Nat.cast_pow] at hl
  have ht := mul_le_mul_of_nonneg_right hl (B_pos r).le
  have hs := mul_le_mul_of_nonneg_right hy.sparse (sq_nonneg (r:ℝ))
  have hu := mul_le_mul_of_nonneg_left hb (pow_nonneg (Nat.cast_nonneg (α:=ℝ) r) 3)
  have he : 100000*(r:ℝ)^2 ≤ (sift n p r (line a m (r^3))).card :=
    le_of_mul_le_mul_right (by linarith only [ht,hs,hu]) (B_pos r)
  exact_mod_cast he

def band (p U V : ℕ) := (pool U V).erase p

def Excess (n p r : ℕ) (S : Finset ℕ) := ∃ U V, r ≤ U ∧ U < V ∧ V ≤ U^2 ∧ V ≤ r^23 ∧
    32*r^2 ≤ (sift n p U S).card ∧
    0.10 * (sift n p U S).card ≤ ∑ q ∈ band p U V, ∑ i ∈ sift n p U S,
      (seen n i q - 2/(q:ℝ))

theorem band_budget (hy : Ready Y r) (hr : r ≤ U) (hv : V ≤ U^2) (p : ℕ) :
    ∑ q ∈ band p U V, 2/(q:ℝ) ≤ 0.70 := by
  have hp := hy.pos.trans_le hr
  have hh := Real.log_le_log (by exact_mod_cast hy.pos : (0:ℝ) < r) (by exact_mod_cast hr : (r:ℝ) ≤ U)
  rcases Nat.eq_zero_or_pos V with hV|hV
  · subst V; rw [band,Rows5.no_pool (Nat.zero_le _),erase_empty,sum_empty];norm_num
  have hv' := Real.log_le_log (by exact_mod_cast hV : (0:ℝ) < V)
    (by exact_mod_cast hv : (V:ℝ) ≤ U^2)
  rw [Real.log_pow,Nat.cast_ofNat] at hv'
  apply le_trans _ (LastPair.budget hp (hy.log.trans hh) (by norm_num : (0:ℝ) < 2)
    (by linarith only [Real.log_two_lt_d9] : Real.log 2 + 0.00002 ≤ 0.70) (by norm_num) hv')
  exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun _ _ _ => by positivity

theorem removed (n p U V : ℕ) (S : Finset ℕ) :
    ((sift n p U S).card:ℝ) ≤ (sift n p V S).card +
      ∑ q ∈ band p U V, ∑ i ∈ sift n p U S, seen n i q := by
  have ht (i : ℕ) (hi : i ∈ sift n p U S) :
      (1:ℝ) ≤ (if i ∈ sift n p V S then 1 else 0) + ∑ q ∈ band p U V, seen n i q := by
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => seen_nn ..)
    next h =>
      obtain ⟨hi,hs⟩ := mem_filter.mp hi
      simp only [sift,mem_filter,hi,true_and,skip] at h
      push Not at h
      obtain ⟨q,hq,hne,hd⟩ := h
      obtain ⟨hq,hm,hv⟩ := mem_primes.mp hq
      have h₀ : U < q := lt_of_not_ge fun hu => hs q (mem_primes.mpr ⟨hq,hm,hu⟩) hne hd
      rw [zero_add]
      apply le_trans _ (single_le_sum (fun t _ => seen_nn n i t) (show q ∈ band p U V from
        mem_erase.mpr ⟨hne,mem_pool.mpr ⟨hq,hm,hv,h₀⟩⟩))
      rw [seen,if_pos hd]
  have he := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    filter_mem_eq_inter,sum_comm] at he
  exact he.trans (add_le_add_left (by exact_mod_cast card_le_card (inter_subset_right
    (s₁:=sift n p U S) (s₂:=sift n p V S))) _)

end
end A262954.Shorten
