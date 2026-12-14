import R4ak
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}

def penalty (S : Finset ℕ) := ∑ p ∈ S, 12/(p:ℝ)^2

theorem penalty_le (hz : 100 ≤ Z) (hs : S ⊆ Ioc Z M) : penalty S ≤ 1/4 := by
  have he := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)^2)
    hs (fun _ _ _ => by positivity)).trans (Straight.series_le (by omega : 0 < Z) M)
  have hh : (100:ℝ) ≤ Z := by exact_mod_cast hz
  have hl := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100) hh
  have hu : penalty S = 12 * ∑ p ∈ S, 1/(p:ℝ)^2 := by
    simp [penalty,mul_sum,div_eq_mul_inv]
  rw [hu]
  linarith

theorem avg_start (r : ℕ → ℝ) (X : ℕ) :
    avg (coeff r ∅) X = series reciprocal X := by
  refine sum_congr rfl fun n hn => ?_
  rw [coeff_empty r (mem_Icc.mp hn).1,reciprocal]
  ring

theorem avg_start_abs (X : ℕ) : |series reciprocal X| ≤ 2 := by
  have he := reciprocal_variation (Nat.zero_le X)
  norm_num [series,reciprocal] at he ⊢
  linarith

theorem loss_bound (hz : 100 ≤ Z) (hs : S ⊆ Ioc Z M)
    (hv : ∀ p ∈ S, p.Prime ∧ p%4=3 ∧ r p = 2) (X : ℕ) :
    |avg (coeff r S) X - series reciprocal X| ≤ penalty S := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp [avg_start,penalty]
  | @insert p S hp ih =>
    have ht := (insert_subset_iff.mp hs).2
    obtain ⟨hp',hr,hv'⟩ := hv p (mem_insert_self ..)
    have hu := ih ht fun q hq => hv q (mem_insert_of_mem hq)
    have ha (Y : ℕ) : |avg (coeff r S) Y| ≤ 3 := by
      have hi := (abs_sub_abs_le_abs_sub ..).trans ((hu Y).trans (penalty_le hz ht))
      linarith only [hi,avg_start_abs Y]
    rw [avg_diff,add_comm,add_sub_assoc,penalty,sum_insert hp]
    exact (abs_add_le ..).trans (add_le_add (bad_cost hp' hp hr hv' ha X) (hu X))


def acceptable (r : ℕ → ℝ) (p : ℕ) := p.Prime ∧ (r p = 0 ∨ p%4=3 ∧ r p = 1)

theorem raise_bound (hs : ∀ X, 0 < X → 1/4 ≤ avg (coeff r S) X)
    (ht : ∀ p ∈ T, acceptable r p) (hx : 0 < X) :
    1/4 ≤ avg (coeff r (T ∪ S)) X := by
  induction T using Finset.induction_on generalizing X with
  | empty => simpa using hs X hx
  | @insert p T hp ih =>
    have hh {Y : ℕ} (hy : 0 < Y) := ih (fun q hq => ht q (mem_insert_of_mem hq)) hy
    rw [insert_union]
    by_cases h : p ∈ T ∪ S
    · rw [insert_eq_of_mem h]; exact hh hx
    have ha (Y : ℕ) : 0 ≤ avg (coeff r (T ∪ S)) Y := by
      rcases Nat.eq_zero_or_pos Y with he|he
      · simp [he]
      exact le_trans (by norm_num) (hh he)
    obtain ⟨hpr,hv⟩ := ht p (mem_insert_self ..)
    rw [avg_diff]
    exact (hh hx).trans (le_add_of_nonneg_right (good_diff hpr h hv ha X))

def Suitable (Z M : ℕ) (r : ℕ → ℝ) :=
  ∀ p ∈ Straight.ps 0 M, r p = 0 ∨ (Z < p ∧ p%4=3 ∧ (r p = 1 ∨ r p = 2))

theorem avg_lower (hz : 100 ≤ Z) (hr : Suitable Z M r) (hx : 0 < X) :
    1/4 ≤ avg (coeff r (Straight.ps 0 M)) X := by
  let S := (Straight.ps 0 M).filter fun p => r p = 2
  have he (p : ℕ) (hp : p ∈ S) : p ∈ Ioc Z M ∧ p.Prime ∧ p%4=3 ∧ r p = 2 := by
    obtain ⟨hp,hv⟩ := mem_filter.mp hp
    obtain ⟨_,hu,ht⟩ := Straight.mem_ps.mp hp
    obtain h|⟨h₁,h₂,_⟩ := hr p hp
    · linarith
    exact ⟨mem_Ioc.mpr ⟨h₁,hu⟩,ht,h₂,hv⟩
  have hs : S ⊆ Ioc Z M := fun p h => (he p h).1
  have h₀ (Y : ℕ) (hy : 0 < Y) : 1/4 ≤ avg (coeff r S) Y := by
    have h₁ := (abs_le.mp ((loss_bound hz hs (fun p h => (he p h).2) Y).trans
      (penalty_le hz hs))).1
    linarith only [h₁,reciprocal_pos hy]
  have hsub : S ⊆ Straight.ps 0 M := filter_subset ..
  have hh : ∀ p ∈ Straight.ps 0 M \ S, acceptable r p := by
    intro p hp
    obtain ⟨hp,he'⟩ := mem_sdiff.mp hp
    refine ⟨(Straight.mem_ps.mp hp).2.2,?_⟩
    obtain h|⟨_,hm,hv|hv⟩ := hr p hp
    · exact .inl h
    · exact .inr ⟨hm,hv⟩
    exact (he' (mem_filter.mpr ⟨hp,hv⟩)).elim
  have hu := raise_bound h₀ hh hx
  rwa [sdiff_union_of_subset hsub] at hu

end
end Uniform


end A262954
