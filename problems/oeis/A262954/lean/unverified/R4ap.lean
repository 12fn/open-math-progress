import R4ao
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}
open RedLog (pool mem_pool pool_sub)
open Straight (ps w)
open ArithmeticFunction

def short (Z M : ℕ) := (pool Z M).powerset.filter fun d => modulus d ≤ M
def total (r : ℕ → ℝ) (Z M : ℕ) := ∑ d ∈ short Z M, w r d
def logTotal (r : ℕ → ℝ) (Z M : ℕ) := ∑ d ∈ short Z M, w r d*height d

theorem short_mem : d ∈ short Z M ↔ d ⊆ pool Z M ∧ modulus d ≤ M := by
  simp only [short,mem_filter,mem_powerset]

theorem log_mark (r : ℕ → ℝ) (Z M : ℕ) :
    logTotal r Z M = ∑ p ∈ pool Z M, ∑ d ∈ short Z M,
      if p ∈ d then w r d * Real.log p else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (short_mem.mp hd).1,← mul_sum]
  rfl

theorem log_reindex (hp : p ∈ pool Z M) (r : ℕ → ℝ) :
    (∑ d ∈ short Z M, if p ∈ d then w r d * Real.log p else 0) =
      ∑ d ∈ (pool Z M).powerset, if p ∉ d ∧ p*modulus d ≤ M then
        w r d * (r p * Real.log p) else 0 := by
  rw [← sum_filter,← sum_filter]
  symm
  refine sum_bij' (fun d _ => insert p d) (fun d _ => d.erase p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,he,hb⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨short_mem.mpr ⟨insert_subset hp (mem_powerset.mp hd),?_⟩,
      mem_insert_self ..⟩
    rw [modulus,prod_insert he]
    exact hb
  · intro d hd
    obtain ⟨hd,hp'⟩ := mem_filter.mp hd
    obtain ⟨hs,hu⟩ := short_mem.mp hd
    exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset p d).trans hs),notMem_erase p d,
      by rw [modulus,mul_prod_erase _ (fun x => x) hp']; exact hu⟩
  · intro d hd; exact erase_insert (mem_filter.mp hd).2.1
  · intro d hd; exact insert_erase (mem_filter.mp hd).2
  · intro d hd
    rw [w,w,prod_insert (mem_filter.mp hd).2.1]
    ring


theorem inner_bound (hr : Suitable Z M r) (hd : d ⊆ pool Z M) :
    (∑ p ∈ pool Z M, if p ∉ d ∧ p*modulus d ≤ M then
        w r d * (r p * Real.log p) else 0) ≤ 14 * M * (w r d / modulus d) := by
  let s := (pool Z M).filter fun p => p ∉ d ∧ p*modulus d ≤ M
  have hi := Straight.mod_val (hd.trans (pool_sub ..))
  have hs : s ⊆ Icc 1 (M/modulus d) := fun p h => mem_Icc.mpr
    ⟨(mem_pool.mp (mem_filter.mp h).1).1.pos,(Nat.le_div_iff_mul_le hi).mpr (mem_filter.mp h).2.2⟩
  have hu := (sum_le_sum_of_subset_of_nonneg hs (f:=fun p => Λ p)
    (fun _ _ _ => vonMangoldt_nonneg)).trans (psi_bound _)
  have he : ∑ p ∈ s, r p * Real.log p ≤ 2 * ∑ p ∈ s, Λ p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have ht := (mem_filter.mp hp).1
    have ha := (mem_pool.mp ht).1
    rw [vonMangoldt_apply_prime ha]
    exact mul_le_mul_of_nonneg_right (size_rate hr ht).2 (Real.log_nonneg (by exact_mod_cast ha.pos))
  rw [← sum_filter,← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left he (num_nn hr hd))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 2)) (num_nn hr hd))
  ring_nf
  exact le_rfl

theorem logTotal_le (hr : Suitable Z M r) :
    logTotal r Z M ≤ 14*M*recipSum r Z M := by
  rw [log_mark]
  rw [sum_congr rfl (show ∀ p ∈ pool Z M,
    (∑ d ∈ short Z M, if p ∈ d then w r d * Real.log p else 0) =
      ∑ d ∈ (pool Z M).powerset, if p ∉ d ∧ p*modulus d ≤ M then
        w r d * (r p * Real.log p) else 0 from fun p hp => log_reindex hp r)]
  rw [sum_comm,recipSum,mul_sum]
  exact sum_le_sum fun d hd => inner_bound hr (mem_powerset.mp hd)


theorem total_log (hm : 0 < M) (hr : Suitable Z M r) :
    total r Z M * Real.log M ≤ 15*M*recipSum r Z M := by
  have h₁ : (∑ d ∈ short Z M, w r d / modulus d) ≤ recipSum r Z M :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun d hd _ =>
      div_nonneg (num_nn hr (mem_powerset.mp hd)) (Nat.cast_nonneg _))
  have h₂ : total r Z M * Real.log M ≤ logTotal r Z M +
      M*(∑ d ∈ short Z M, w r d / modulus d) := by
    rw [total,sum_mul,logTotal,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hs := (short_mem.mp hd).1
    have he := hs.trans (pool_sub ..)
    have hp : 0 < (modulus d:ℝ) := by exact_mod_cast Straight.mod_val he
    have hv := Real.log_le_self (by positivity : 0 ≤ (M:ℝ)/modulus d)
    rw [Real.log_div (by positivity) hp.ne',← Straight.mod_height he] at hv
    rw [mul_div_left_comm (M:ℝ)]
    linarith only [mul_le_mul_of_nonneg_left hv (num_nn hr hs)]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) M),logTotal_le hr]

theorem total_small (hz : 0 < Z) (hl : 10000 ≤ Real.log Z) (hc : 4*C ≤ Real.log Z)
    (hm : Z ≤ M) (hr : Suitable Z M r) :
    8*total r Z M ≤ M/16 := by
  have hp : 0 < Real.log Z := by linarith
  have hh := Real.log_le_log (by exact_mod_cast hz : (0:ℝ) < Z)
    (by exact_mod_cast hm : _ ≤ (M:ℝ))
  have hv := hp.trans_le hh
  have hu := (total_log (hz.trans_le hm) hr).trans (mul_le_mul_of_nonneg_left
    (recip_bound hz hp hc hm hr) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ hp] at hu
  have hn : 0 ≤ total r Z M := sum_nonneg fun _ h => num_nn hr (short_mem.mp h).1
  apply le_of_mul_le_mul_right _ hv
  linarith only [hu,mul_le_mul_of_nonneg_left hl
    (show 0 ≤ total r Z M*Real.log M by positivity),show 0 ≤ (M:ℝ)*Real.log M by positivity]

end
end Uniform


end A262954
