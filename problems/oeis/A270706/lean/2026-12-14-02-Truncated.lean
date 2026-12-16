import CompleteMoment
namespace A270706
namespace Moment
open Finset Real
noncomputable section

lemma coeff_unit {q : ℕ} (hq : 0 < q) (n : ℕ) : |coeffMean n q| ≤ 1 := by
  rw [coeffMean,abs_div,Nat.abs_cast,abs_mul,div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_mul (chi_abs q) (prim_abs hq n) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma partial_period {q : ℕ} {f : ℕ → ℝ} (hq : 0 < q) (hc : cycles q f)
    (hb : ∀ n, |f n| ≤ 1) (N : ℕ) :
    |∑ n ∈ range N, f n| ≤ N*|avg q f| + q := by
  conv_lhs => arg 1; lhs; arg 1; rw [←Nat.div_add_mod N q]
  rw [sum_range_add,sum_periods hc]
  apply (abs_add_le ..).trans
  apply add_le_add
  · have he : (∑ n ∈ range q, f n) = q*avg q f := by
      rw [avg,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    rw [he,←mul_assoc,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N q) (abs_nonneg _)
  · apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (sum_le_sum (s := range (N%q)) fun i _ => hb (q*(N/q)+i))
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast (Nat.mod_lt N hq).le

def simple {s : ℕ} (u : Fin s → ℕ) (n : ℕ) := ∏ i, coeffMean n (u i)

lemma simple_cycle {s m : ℕ} {u : Fin s → ℕ} (h : u ∈ box s m) : cycles m (simple u) := by
  intro a b he
  apply prod_congr rfl
  intro i _
  exact coeff_cycle _ (he.of_dvd (Nat.mem_divisors.mp (mem_box.mp h i)).1)

lemma simple_ave {s B m : ℕ} {u : Fin s → ℕ} (hu : ∀ i, B ≤ u i) :
    boost B ^ s * |avg m (simple u)| ≤ |avg m (tensor u)| := by
  have he : tensor u = fun n => (∏ i, boost (u i)) * simple u n := by
    funext n
    simp [tensor,simple,raised,prod_mul_distrib]
  have hn : 0 ≤ ∏ i, boost (u i) := prod_nonneg fun _ _ => boost_nonneg _
  rw [he,avg_mul,abs_mul,abs_of_nonneg hn]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h : ∏ _i : Fin s, boost B ≤ ∏ i, boost (u i) := by
    apply prod_le_prod (fun _ _ => boost_nonneg _)
    intro i _
    apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu i) (by norm_num)
  simpa using h

lemma simple_sum {s H m : ℕ} {u : Fin s → ℕ} (hm : 0 < m)
    (hu : u ∈ box s m) (hH : ∀ i, u i ≤ H) (N : ℕ) :
    |∑ n ∈ range N, simple u n| ≤ N*|avg m (simple u)| + (H:ℝ)^s := by
  let q := ∏ i, u i
  have hi (i) := Nat.pos_of_mem_divisors (mem_box.mp hu i)
  have hq : 0 < q := prod_pos (fun i _ => hi i)
  have hp : u ∈ box s q := mem_box.mpr fun i =>
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem _ (mem_univ i),hq.ne'⟩
  have hc : cycles q (simple u) := simple_cycle hp
  have hd : avg m (simple u) = avg q (simple u) :=
    (avg_dvd (simple_cycle hu) (Nat.mul_pos hm hq) (dvd_mul_right ..)).symm.trans
      (avg_dvd hc (Nat.mul_pos hm hq) (dvd_mul_left ..))
  rw [hd]
  have hb (n : ℕ) : |simple u n| ≤ 1 := by
    rw [simple,Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => coeff_unit (hi i) n)
  apply (partial_period hq hc hb N).trans
  apply add_le_add_right
  have hj : q ≤ H^s := by
    simpa using (prod_le_prod (s := univ) (f := u) (g := fun _ => H) (fun _ _ => Nat.zero_le _) (fun i _ => hH i))
  exact_mod_cast hj

end
end Moment
end A270706
