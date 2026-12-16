import CoreG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def ladder (s : Multiset ℕ) (k : ℕ) : ℤ := (fwdDiff 1)^[k] (counts s) 0

lemma ladder_top (s : Multiset ℕ) : ladder s s.sum ≠ 0 := by
  have h := top_count s
  rw [gen_at_one] at h
  intro hz
  change (fwdDiff 1)^[s.sum] (counts s) 0 = 0 at hz
  rw [hz, zero_mul] at h
  exact (show (s.sum.factorial : ℤ) ≠ 0 by positivity) h.symm

lemma ladder_end (s : Multiset ℕ) {k : ℕ} (h : s.sum < k) : ladder s k = 0 := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le h
  rw [ladder, hl, add_comm, Function.iterate_add_apply, counts_diff]
  rw [Function.iterate_fixed (show fwdDiff 1 (0 : ℕ → ℤ) = 0 by ext; simp [fwdDiff])]
  rfl

lemma newton_counts (s : Multiset ℕ) (i : ℕ) :
    counts s i = ∑ k ∈ Finset.range (s.sum+1), (i.choose k : ℤ) * ladder s k := by
  have h := shift_eq_sum_fwdDiff_iter 1 (counts s) i 0
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, zero_add] at h
  rw [h]
  rcases le_total i s.sum with hi|hi
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi))
    intro k hk hnk
    simp only [Finset.mem_range] at hnk
    simp [Nat.choose_eq_zero_of_lt (show i < k by omega)]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi))
    intro k hk hnk
    simp only [Finset.mem_range] at hnk
    exact mul_eq_zero_of_right _ (ladder_end s (by omega))


lemma choose_head (i a k : ℕ) :
    (((a+i).choose a : ℤ) * i.choose k) =
    ((a+k).choose k : ℤ) * padded {a+k} k i := by
  by_cases h : i < k
  · simp [padded,h,Nat.choose_eq_zero_of_lt h]
  rw [padded, if_neg h, show counts {a+k} (i-k) = ((a+i).choose (a+k) : ℤ) by
    simp [counts,sigPolyVal_singleton, show a+k+(i-k+1)-1 = a+i by omega]]
  rw [mul_comm (((a+k).choose k : ℤ)), ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.choose_symm_add (a := a) (b := k), Nat.choose_mul (n := a+i) (k := a+k) (s := a) (by omega)]
  simp

lemma newton_head (s : Multiset ℕ) (a : ℕ) :
    counts (a ::ₘ s) =
      ∑ k ∈ Finset.range (s.sum+1), (ladder s k * ((a+k).choose k : ℤ)) •
        padded {a+k} k := by
  ext i
  rw [counts_cons, newton_counts s, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, choose_head]
  ring

lemma gen_linear (d : ℕ) (I : Finset ℕ) (c : ℕ → ℤ) (f : ℕ → ℕ → ℤ) :
    gen d (∑ k ∈ I, (c k) • f k) = ∑ k ∈ I, C (c k) * gen d (f k) := by
  induction d generalizing f with
  | zero => simp [gen,Finset.sum_apply]
  | succ d ih =>
    have eq : fwdDiff 1 (∑ k ∈ I, c k • f k) = ∑ k ∈ I, c k • fwdDiff 1 (f k) := by
      ext i
      simp [fwdDiff, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [gen,eq,ih,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring


lemma gen_pad_flat {d b k : ℕ} (hk : k ≤ b) (hd : b ≤ d) :
    gen d (padded {b} k) = X^k * (1-X)^(d-b) := by
  induction k with
  | zero =>
    rw [show padded {b} 0 = counts {b} by ext i; simp [padded], single_gen b d hd,
        pow_zero,one_mul]
  | succ k ih =>
    have ht : (fun i => padded {b} (k+1) (i+1)) = padded {b} k := by
      ext i
      simp [padded]
    have hz := interp_diff (padded_interp (Multiset.mem_singleton_self b) hk)
    rw [Multiset.sum_singleton] at hz
    have hh : (fwdDiff 1)^[d+1] (padded {b} (k+1)) = 0 := by
      rw [show d+1 = (d-b)+(b+1) by omega, Function.iterate_add_apply,hz,
        Function.iterate_fixed (show fwdDiff 1 (0 : ℕ → ℤ) = 0 by ext; simp [fwdDiff])]
    rw [gen_tail _ _ hh, ht, ih (by omega),
        show padded {b} (k+1) 0 = 0 by simp [padded], map_zero, mul_zero, zero_add,
        pow_succ', mul_assoc]

lemma head_formula (s : Multiset ℕ) (a : ℕ) :
    gen (a ::ₘ s).sum (counts (a ::ₘ s)) =
    ∑ k ∈ Finset.range (s.sum+1), C (ladder s k * ((a+k).choose k : ℤ)) *
      (X^k * (1-X)^(s.sum-k)) := by
  rw [newton_head,gen_linear, Multiset.sum_cons]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [gen_pad_flat (by omega) (by omega), Nat.add_sub_add_left]

end
end Granvik
