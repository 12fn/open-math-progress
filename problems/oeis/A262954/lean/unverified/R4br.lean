import R4bq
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

def starts (n J : ℕ) (c : ℕ × ℕ) (B : Finset ℕ) :=
  (ground n).powerset.filter fun A =>
    A.Nonempty ∧ ordered A B ∧ A ∪ B ∈ cell n J c.1 c.2

theorem starts_mem : A ∈ starts n J c B ↔
    A ⊆ ground n ∧ A.Nonempty ∧ ordered A B ∧ A ∪ B ∈ cell n J c.1 c.2 := by simp [starts]

theorem separate (h : ordered A B) : (A ∪ B) \ A = B := by
  ext p
  simp only [mem_sdiff,mem_union]
  exact ⟨fun he => he.1.resolve_left he.2,fun hp =>
    ⟨.inr hp,fun hu => (h p hu p hp).false⟩⟩

theorem first_of_start (h : A ∈ starts n J c B) : A ∈ initials (A ∪ B) := by
  obtain ⟨_,hn,ho,_⟩ := starts_mem.mp h
  rw [initials_mem,separate ho]
  exact ⟨subset_union_left,hn,ho⟩

theorem starts_of_first (hd : d ∈ cell n J c.1 c.2) (ha : A ∈ initials d) :
    A ∈ starts n J c (d \ A) := by
  obtain ⟨hs,hn,ho⟩ := initials_mem.mp ha
  rw [starts_mem,union_sdiff_of_subset hs]
  exact ⟨hs.trans (cell_iff.mp hd).1,hn,ho,hd⟩

theorem cell_level (he : c ∈ keys n J X) (hd : d ∈ cell n J c.1 c.2) :
    d ∈ level n (8*n+1) := by
  rw [← cell_fiber he] at hd
  obtain ⟨hh,hp⟩ := mem_filter.mp (main_sub n J X (mem_filter.mp hd).1)
  have hl := below_limit hh hp
  exact level_mem.mpr ⟨(first_mem.mp hh).1,by omega⟩


def sumPivot (n H r J : ℕ) (c : ℕ × ℕ) (B : Finset ℕ) :=
  (-1:ℝ)^c.1 * ∑ A ∈ starts n J c B, pivot n H r A

theorem collect (he : c ∈ keys n J X) (H r : ℕ) :
    signedErr n H r J c = ∑ B ∈ level n (8*n+1), w (rate n) B * sumPivot n H r J c B := by
  simp only [signedErr,total,err_pivots,sumPivot,mul_sum]
  rw [sum_sigma' (σ:=fun _ => Finset ℕ),sum_sigma' (σ:=fun _ => Finset ℕ)]
  refine sum_bij (fun x _ => ⟨x.1 \ x.2,x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,ha⟩ := mem_sigma.mp hx
    exact mem_sigma.mpr ⟨downward (cell_level he hx) sdiff_subset,starts_of_first hx ha⟩
  · rintro ⟨d,A⟩ hx ⟨e,B⟩ hy h
    obtain ⟨h₁,h₂⟩ := Sigma.mk.inj h
    change d \ A = e \ B at h₁
    have h₃ : A = B := eq_of_heq h₂
    subst B
    have hd : A ⊆ d := (initials_mem.mp (mem_sigma.mp hx).2).1
    have he' : A ⊆ e := (initials_mem.mp (mem_sigma.mp hy).2).1
    have hh := congrArg (A ∪ ·) h₁
    rw [union_sdiff_of_subset hd,union_sdiff_of_subset he'] at hh
    subst e
    rfl
  · rintro ⟨B,A⟩ hx
    have hh : A ∈ starts n J c B := (mem_sigma.mp hx).2
    obtain ⟨_,_,ho,hd⟩ := starts_mem.mp hh
    exact ⟨⟨A ∪ B,A⟩,mem_sigma.mpr ⟨hd,first_of_start hh⟩,by simp [separate ho]⟩
  intro x _
  exact mul_left_comm .. 

theorem pivot_peak (he : c ∈ keys n J X) (H r : ℕ) :
    ∃ B ∈ level n (8*n+1), signedErr n H r J c ≤ volume n (8*n+1)*sumPivot n H r J c B := by
  have h : (level n (8*n+1)).Nonempty :=
    ⟨∅,level_mem.mpr ⟨empty_subset _,by simp [modulus]⟩⟩
  obtain ⟨B,hB,hp⟩ := exists_max_image _ (sumPivot n H r J c) h
  refine ⟨B,hB,?_⟩
  rw [collect he,volume,sum_mul]
  exact sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hp d hd) (rate_nn ..))


def charge (n : ℕ) := pressure n (order n) * (bits n:ℝ)

theorem charge_pos (n : ℕ) : 0 < charge n :=
  mul_pos (pressure_pos ..) (by exact_mod_cast bits_pos n)

theorem force_pivot (hn : 1000000 < n) (hm : misses n r) :
    ∃ c ∈ interval n, ∃ B ∈ level n (8*n+1),
      (Explicit.length n:ℝ)/32 ≤ charge n * sumPivot n (Explicit.length n) r (order n) c B := by
  have hp : 0 < Explicit.length n := by have := Explicit.length_two hn; omega
  obtain ⟨c,hc,he⟩ := all_key hn hm
  obtain ⟨B,hB,hq⟩ := pivot_peak hc (Explicit.length n) r
  have hh := he.trans (mul_le_mul_of_nonneg_left hq (pressure_pos ..).le)
  have ht := pos_of_mul_pos_right ((by positivity : (0:ℝ)<3*Explicit.length n/32).trans_le hh)
    (pressure_pos ..).le
  have hv := pos_of_mul_pos_right ht (sum_nonneg fun _ _ => rate_nn ..)
  have hu := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (vol_small n) hv.le) (pressure_pos ..).le)
  exact ⟨c,hc,B,hB,by unfold charge; linarith only [hu]⟩

theorem pivot_term (hd : d ⊆ ground n) (ha : d.Nonempty) (H r : ℕ) :
    let p := d.max' ha
    pivot n H r d = ∑ i ∈ range H,
      if modulus (d.erase p) ∣ Sift.residual n (r+3*i) then
        rate n p - (if p ∣ Sift.residual n (r+3*i) then 1 else 0) else 0 := by
  simp only [pivot,dif_pos ha,sample,seen_value ((erase_subset ..).trans hd)]
  refine sum_congr rfl fun i hi => ?_
  split <;> simp [seen]

end
end Moments


end A262954
