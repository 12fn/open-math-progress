import Weigh
namespace A270706.Average
open Finset Real Filter Smooth
noncomputable section
open scoped Classical

lemma G_dvd (x : ℕ) : 8 ∣ G x := by
  have h := shift_mod 0 (x:ℤ)
  have he : shift 0 x = 1 - (G x:ℤ) := by simp [shift,G]
  rw [he] at h
  omega

lemma mock (x : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, ¬ 2 ∣ q) :
    ∃ n : ℕ, ∀ q ∈ s, ∀ y : ℕ, G (1+y) ≡ G (1+x) [MOD q] ↔
      (q:ℤ) ∣ shift n (y+1) := by
  let P := ∏ q ∈ s,q
  have ho : P%2 = 1 := by
    have h : ¬ 2 ∣ P := by
      intro h
      obtain ⟨p,hp,hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
      exact hs p hp hd
    omega
  have he := odd_sq_mod ho
  obtain ⟨k,hk⟩ := G_dvd (1+x)
  let n := k + P^2/8
  have hn : 8*n+1 = G (1+x) + P^2 := by unfold n;omega
  refine ⟨n,fun q hq y => ?_⟩
  have hd : (q:ℤ) ∣ (P:ℤ)^2 := by
    exact_mod_cast (dvd_pow (dvd_prod_of_mem (fun q : ℕ => q) hq) (by decide : 2 ≠ 0) : q ∣ P^2)
  have hh : shift n (y+1) = ((G (1+x):ℤ) - G (1+y)) + (P:ℤ)^2 := by
    have hv := congrArg (Nat.cast : ℕ → ℤ) hn
    push_cast at hv
    unfold shift
    rw [hv]
    simp only [G,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  rw [hh,Nat.modEq_iff_dvd,dvd_add_left hd]



lemma partial_bound {K d : ℕ} (hk : 2 ≤ K) (hd : d ≤ K) (n : ℕ) :
    (∑ q ∈ Icc 1 d, ((rootsAt n q).card:ℝ)/q) ≤ penalty K * (1+log d) := by
  let f := fun i : ℕ => ((rootsAt n (i+1)).card:ℝ) - penalty K
  let g := fun i : ℕ => 1/((i+1:ℕ):ℝ)
  have hsum (F : ℕ → ℝ) (k : ℕ) :
      ∑ i ∈ range k, F (i+1) = ∑ q ∈ Icc 1 k,F q := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,sum_Icc_succ_top (by omega)]
  have he (k : ℕ) (h : k ≤ K) : ∑ i ∈ range k,f i ≤ 0 := by
    unfold f
    rw [sum_sub_distrib,hsum (fun q => ((rootsAt n q).card:ℝ)),sum_const,card_range,nsmul_eq_mul]
    exact sub_nonpos.mpr (root_sum hk h n)
  have hn : ∑ i ∈ range d,g i * f i ≤ 0 := by
    rw [abel]
    apply add_nonpos
    · exact mul_nonpos_of_nonneg_of_nonpos (by unfold g;positivity) (he d hd)
    · refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos ?_ (he _ ((mem_range.mp hi).trans_le hd))
      unfold g
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast;linarith))
  have h0 : ∑ q ∈ Icc 1 d, (1/(q:ℝ))*(((rootsAt n q).card:ℝ)-penalty K) ≤ 0 := by
    rw [←hsum]
    exact hn
  simp only [mul_sub,sum_sub_distrib,one_div,inv_mul_eq_div] at h0
  apply (sub_nonpos.mp h0).trans
  have h1 := mul_le_mul_of_nonneg_left (sum_recip (s:=Icc 1 d) (Subset.refl _))
    (penalty_pos hk).le
  simpa only [mul_sum,mul_one_div] using h1

lemma column {B X d K : ℕ} (hb : 0 < B) (hk : 2 ≤ K) (hd : d ≤ K)
    (s : Finset ℕ) (hs : s ⊆ Icc (B+1) d) (ho : ∀ q ∈ s, ¬ 2 ∣ q)
    (x j : ℕ) (hj : j ≤ X) :
    ∑ q ∈ s, ∑ y ∈ range j, collision q x y ≤
      (1 + (X:ℝ)/B)*(penalty K*(1+log d)) := by
  obtain ⟨n,hn⟩ := mock x s ho
  have hs' : s ⊆ Icc 1 d := hs.trans (Icc_subset_Icc (by omega) le_rfl)
  have h1 := (sum_le_sum_of_subset_of_nonneg hs' (f:=fun q => ((rootsAt n q).card:ℝ)/q)
    (by intros;positivity)).trans (partial_bound hk hd n)
  apply le_trans _ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' := (mem_Icc.mp (hs hq)).1
  have he : (∑ y ∈ range j, collision q x y) = incidences n q j 0 / q := by
    simp only [collision,hn q hq,incidences,hitShift,zero_add,sum_div,ite_div,zero_div]
  rw [he]
  have h2 := (abs_le.mp (incidences_error (by omega : 0 < q) n j 0)).2
  have h3 : (j:ℝ)/q ≤ (X:ℝ)/B :=
    div_le_div₀ (by positivity) (by exact_mod_cast hj) (by positivity)
      (by exact_mod_cast (by omega : B ≤ q))
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) (rootsAt n q).card)]

end
end A270706.Average
