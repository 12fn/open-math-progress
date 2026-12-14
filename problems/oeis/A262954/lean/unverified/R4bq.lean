import R4bp
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}
variable {c : ℕ × ℕ} {F G : ℕ → ℕ} {a : Input} {U : ℕ → ℕ}
variable {A B : Finset ℕ}

def ordered (A B : Finset ℕ) := ∀ a ∈ A, ∀ b ∈ B, a < b
def initials (d : Finset ℕ) :=
  d.powerset.filter fun A => A.Nonempty ∧ ordered A (d \ A)

theorem initials_mem : A ∈ initials d ↔ A ⊆ d ∧ A.Nonempty ∧ ordered A (d \ A) := by
  simp [initials]

theorem initials_self (hd : d.Nonempty) : d ∈ initials d := by
  simp [initials_mem,hd,ordered]

theorem initials_insert (hp : ∀ x ∈ d, x < p) :
    initials (insert p d) = insert (insert p d) (initials d) := by
  ext A
  rw [mem_insert,initials_mem,initials_mem]
  constructor
  · rintro ⟨hs,hn,ho⟩
    by_cases h : p ∈ A
    · left
      apply Subset.antisymm hs
      intro x hx
      by_contra hu
      have he := ho p h x (mem_sdiff.mpr ⟨hx,hu⟩)
      rcases mem_insert.mp hx with rfl|ht
      · exact he.false
      exact (hp _ ht).not_ge he.le
    right
    have hv : A ⊆ d := fun x hx => (mem_insert.mp (hs hx)).resolve_left (by
      rintro rfl; exact h hx)
    exact ⟨hv,hn,fun x hx y hy => ho x hx y
      (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩)⟩
  rintro (rfl|⟨hs,hn,ho⟩)
  · exact initials_mem.mp (initials_self (insert_nonempty ..))
  refine ⟨hs.trans (subset_insert ..),hn,fun x hx y hy => ?_⟩
  obtain ⟨hy,hu⟩ := mem_sdiff.mp hy
  rcases mem_insert.mp hy with rfl|hy
  · exact hp _ (hs hx)
  exact ho _ hx _ (mem_sdiff.mpr ⟨hy,hu⟩)

theorem max_erase_lt (hd : d.Nonempty) :
    ∀ x ∈ d.erase (d.max' hd), x < d.max' hd := by
  intro x hx
  obtain ⟨he,hx⟩ := mem_erase.mp hx
  exact lt_of_le_of_ne (le_max' d x hx) he


def pivot (n H r : ℕ) (d : Finset ℕ) :=
  if hd : d.Nonempty then
    let p := d.max' hd
    ∑ i ∈ range H, w (sample n r i) (d.erase p) *
      (rate n p - sample n r i p)
  else 0

theorem pivot_insert (hp : ∀ x ∈ d, x < p) (n H r : ℕ) :
    pivot n H r (insert p d) =
      ∑ i ∈ range H, w (sample n r i) d * (rate n p - sample n r i p) := by
  have he : p ∉ d := fun h => (hp p h).false
  have hv : (insert p d).max' (insert_nonempty ..) = p :=
    (max'_eq_iff ..).mpr ⟨mem_insert_self ..,fun x hx =>
      (mem_insert.mp hx).elim (fun h => h.le) (fun h => (hp _ h).le)⟩
  simp [pivot,hv,erase_insert he]

theorem err_insert (hp : ∀ x ∈ d, x < p) (n H r : ℕ) :
    err n H r (insert p d) = pivot n H r (insert p d) + rate n p * err n H r d := by
  have he : p ∉ d := fun h => (hp p h).false
  rw [pivot_insert hp]
  simp only [err,w,prod_insert he,mul_sub,sum_sub_distrib,← sum_mul]
  simp_rw [mul_comm (sample n r _ p)]
  ring


theorem err_pivots (n H r : ℕ) (d : Finset ℕ) :
    err n H r d = ∑ A ∈ initials d, w (rate n) (d \ A) * pivot n H r A := by
  induction d using Finset.induction_on_max with
  | empty => simp [err_empty,initials,filter_singleton]
  | insert p d hp ih =>
    have he : p ∉ d := fun h => (hp p h).false
    have hu : insert p d ∉ initials d := fun h =>
      he ((initials_mem.mp h).1 (mem_insert_self ..))
    rw [err_insert hp,ih,initials_insert hp,sum_insert hu,sdiff_self,bot_eq_empty,
      show w (rate n) ∅ = 1 from prod_empty,one_mul,mul_sum]
    congr 1
    refine sum_congr rfl fun A hA => ?_
    have hv : p ∉ A := fun h => he ((initials_mem.mp hA).1 h)
    have h₁ : insert p d \ A = insert p (d \ A) := by
      ext x
      simp only [mem_sdiff,mem_insert]
      grind
    rw [h₁,w,w,prod_insert (by simp [he]),mul_assoc]

end
end Moments


end A262954
