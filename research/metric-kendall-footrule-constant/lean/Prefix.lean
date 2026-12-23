import Bound

/- Slicing prefixes at the prefix cost from a different order. -/
open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

namespace InversionBound

structure Table (X : Type) where
  d : X → X → ℝ
  nn : ∀ i j, 0 ≤ d i j
  sym : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0

namespace Table
variable {X : Type} [Fintype X] [LinearOrder X]
  (c : Table X) (r s : X ≃ X)

def low (i j : X) := ∑ k with r k < r j, c.d i k
def val (i : X) := c.low r i i
def part (i j : X) :=
  if c.low r i j + c.d i j ≤ c.val s i then (1:ℝ)
  else if c.val s i ≤ c.low r i j then 0
  else (c.val s i - c.low r i j)/c.d i j

lemma bounds (i j : X) : 0 ≤ c.part r s i j ∧ c.part r s i j ≤ 1 := by
  unfold part
  split
  · norm_num
  split
  · norm_num
  have h : 0 < c.d i j := by linarith
  exact ⟨div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith)⟩

lemma lowNonneg (i j : X) : 0 ≤ c.low r i j :=
  sum_nonneg fun k _ => c.nn i k

lemma lowStep (i : X) {j k : X} (h : r j < r k) :
    c.low r i j + c.d i j ≤ c.low r i k := by
  let U := univ.filter fun u => r u < r j
  have hj : j ∉ U := by simp [U]
  have hs : insert j U ⊆ univ.filter (fun u => r u < r k) := by
    intro u hu
    rcases mem_insert.1 hu with rfl|hu
    · simp [h]
    exact mem_filter.2 ⟨mem_univ _, lt_trans (mem_filter.1 hu).2 h⟩
  rw [add_comm, show c.d i j + c.low r i j = ∑ u ∈ insert j U, c.d i u by
    rw [sum_insert hj]; rfl]
  exact sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => c.nn i u)

lemma early (i : X) {j k : X} (h : r j < r k) (hk : 0 < c.part r s i k) :
    c.part r s i j = 1 := by
  have hs := c.lowStep r i h
  unfold part at *
  rw [if_pos]
  split at hk
  · linarith [c.nn i k]
  split at hk <;> linarith

lemma late (i : X) {j k : X} (h : r j < r k) (hj : c.part r s i j < 1) :
    c.part r s i k = 0 := by
  exact le_antisymm (not_lt.mp fun hk => hj.ne (c.early r s i h hk)) (c.bounds r s i k).1

lemma clipped (i j : X) :
    c.d i j * c.part r s i j = min (c.d i j) (max (c.val s i - c.low r i j) 0) := by
  have hn := c.nn i j
  unfold part
  split
  · rw [mul_one,min_eq_left ((show c.d i j ≤ c.val s i - c.low r i j by linarith).trans
      (le_max_left _ _))]
  split
  · rw [mul_zero,max_eq_right (by linarith),min_eq_right hn]
  rw [max_eq_left (by linarith),min_eq_right (by linarith),mul_div_cancel₀ _ (by linarith)]

lemma partPrefix (i : X) (S : Finset X)
    (hS : ∀ j ∈ S, ∀ k, r k < r j → k ∈ S) :
    ∑ j ∈ S, c.d i j * c.part r s i j = min (∑ j ∈ S, c.d i j) (c.val s i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain hs|hs := S.eq_empty_or_nonempty
    · simp [hs,min_eq_left (show 0 ≤ c.val s i from c.lowNonneg s i i)]
    obtain ⟨j,hj,hm⟩ := S.exists_max_image r hs
    have eq : S.erase j = univ.filter (fun k => r k < r j) := by
      ext k
      simp only [mem_erase,mem_filter,mem_univ,true_and]
      exact ⟨fun ⟨hne,hk⟩ => lt_of_le_of_ne (hm k hk) (r.injective.ne hne),
        fun h => ⟨fun e => h.ne (congrArg r e),hS j hj k h⟩⟩
    have hsmall : ∀ u ∈ S.erase j, ∀ k, r k < r u → k ∈ S.erase j := by
      rw [eq]
      exact fun u hu k hk => mem_filter.2 ⟨mem_univ _,lt_trans hk (mem_filter.1 hu).2⟩
    rw [←sum_erase_add _ _ hj,←sum_erase_add S (c.d i) hj,
      ih _ (erase_ssubset hj) hsmall, c.clipped,eq]
    change min (c.low r i j) _ + _ = min (c.low r i j + c.d i j) _
    have hn := c.nn i j
    rcases le_total (c.val s i) (c.low r i j) with h|h
    · rw [min_eq_right h,max_eq_right (by linarith),min_eq_right hn,
        min_eq_right (by linarith),add_zero]
    rw [min_eq_left h,max_eq_left (by linarith)]
    rcases le_total (c.d i j) (c.val s i - c.low r i j) with hg|hg
    · rw [min_eq_left hg,min_eq_left (by linarith)]
    rw [min_eq_right hg,min_eq_right (by linarith)]
    ring

lemma partTotal (i : X) : ∑ j, c.d i j * c.part r s i j = c.val s i := by
  rw [c.partPrefix r s i univ (fun _ _ _ _ => mem_univ _),min_eq_right]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => c.nn i j)

lemma valInc (i : X) : c.val r i = ∑ j with r j ≤ r i, c.d i j := by
  apply sum_subset
  · exact fun j hj => mem_filter.2 ⟨mem_univ _,(mem_filter.1 hj).2.le⟩
  intro j hj hj'
  have he := eq_of_le_of_not_lt (mem_filter.1 hj).2
    (fun h => hj' (mem_filter.2 ⟨mem_univ _,h⟩))
  rw [r.injective he, c.diag]

lemma paid (i : X) :
    ∑ j with r i < r j, c.d i j * c.part r s i j = max (c.val s i-c.val r i) 0 := by
  have hp := c.partPrefix r s i (univ.filter (fun j => r j ≤ r i))
    (fun j hj k hk => mem_filter.2 ⟨mem_univ _,(hk.trans_le (mem_filter.1 hj).2).le⟩)
  rw [←c.valInc] at hp
  have ht := sum_filter_add_sum_filter_not univ (fun j => r j ≤ r i)
    (fun j => c.d i j * c.part r s i j)
  simp only [not_le,hp,c.partTotal] at ht
  rcases le_total (c.val s i) (c.val r i) with h|h
  · rw [min_eq_right h] at ht
    rw [max_eq_right (by linarith)]
    linarith
  rw [min_eq_left h] at ht
  rw [max_eq_left (by linarith)]
  linarith

lemma unpaid (i : X) :
    ∑ j with r j < r i, c.d i j * (1-c.part r s i j) = max (c.val r i-c.val s i) 0 := by
  have hp := c.partPrefix r s i (univ.filter (fun j => r j < r i))
    (fun j hj k hk => mem_filter.2 ⟨mem_univ _,hk.trans (mem_filter.1 hj).2⟩)
  simp only [mul_sub,mul_one,sum_sub_distrib,hp]
  change c.val r i - min (c.val r i) (c.val s i) = _
  rcases le_total (c.val s i) (c.val r i) with h|h
  · rw [min_eq_right h,max_eq_left (by linarith)]
  rw [min_eq_left h,max_eq_right (by linarith),sub_self]

end Table
end InversionBound
