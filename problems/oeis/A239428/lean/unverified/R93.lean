import R92
namespace A239428.Valley
open Triple (order)
open Finset Filter
open scoped Classical

noncomputable def blockSum (A : ℝ) (p k : ℕ) :=
  ∑ n ∈ irregular A (2^k), (k:ℝ)^p / n

theorem blocks {A : ℝ} (ha : 0 < A) (p : ℕ) : Summable (blockSum A p) := by
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  filter_upwards [fast_decay ha p,eventually_gt_atTop 0] with k hk h
  rw [Real.norm_of_nonneg (show 0 ≤ blockSum A p k by
    exact sum_nonneg fun _ _ => by positivity)]
  let S := irregular A (2^k)
  calc
    _ ≤ ∑ _ ∈ S, (k:ℝ)^p / ↑(2^k:ℕ) := by
      apply sum_le_sum
      intro n hn
      have ht : 2^k < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast ht.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        mul_assoc,← pow_add]
      exact_mod_cast hk

abbrev Site (A : ℝ) := Σ k : ℕ, ↥(irregular A (2^k))

theorem sites {A : ℝ} (ha : 0 < A) (p : ℕ) :
    Summable (fun z : Site A => (z.1:ℝ)^p / z.2.val) := by
  refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have h (k : ℕ) : (∑' n : ↥(irregular A (2^k)), (k:ℝ)^p / n.val) = blockSum A p k := by
    simp only [tsum_fintype,← Finset.attach_eq_univ]
    exact sum_attach (irregular A (2^k)) (fun n => (k:ℝ)^p / n)
  simp only [h]
  exact blocks ha p

def level (n : ℕ) := order (n-1)
def rareSet (A : ℝ) : Set ℕ := {n | n ∈ irregular A (2^level n)}

theorem weighted_summable {A : ℝ} (ha : 0 < A) (p : ℕ) :
    Summable ((rareSet A).indicator fun n => (level n:ℝ)^p / n) := by
  let f := fun n : rareSet A => (⟨level n.val,n.val,n.property⟩ : Site A)
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : Site A => z.2.val) he)
  apply summable_subtype_iff_indicator.mp
  have h := (sites ha p).comp_injective hf
  simpa only [Function.comp_def, f] using h

theorem summable {A : ℝ} (ha : 0 < A) :
    Summable ((rareSet A).indicator fun n => 1/(n:ℝ)) := by
  simpa only [pow_zero] using weighted_summable ha 0
end A239428.Valley
#print axioms A239428.Valley.weighted_summable
