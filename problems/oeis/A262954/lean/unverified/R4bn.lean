import R4bm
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
variable {V : Finset ℕ} {v l : ℕ}

def selection (S : Finset ℕ) (U F : ℕ → ℕ) (V : Finset ℕ) :=
  S.powerset.filter fun d => (∀ p ∈ d, U p ∈ V) ∧ ∀ v ∈ V, (bucket d U v).card = F v

theorem sel_mem : d ∈ selection S U F V ↔
    d ⊆ S ∧ (∀ p ∈ d, U p ∈ V) ∧ ∀ v ∈ V, (bucket d U v).card = F v := by
  simp only [selection,mem_filter,mem_powerset]

theorem bucket_mem : p ∈ bucket d U v ↔ p ∈ d ∧ U p = v := mem_filter

theorem bsub (d : Finset ℕ) (U : ℕ → ℕ) (v : ℕ) : bucket d U v ⊆ d := filter_subset ..

theorem split_buckets (hv : v ∉ V)
    (hd : d ⊆ bucket S U v) (he : e ∈ selection S U F V) :
    bucket (d ∪ e) U v = d ∧ (d ∪ e) \ bucket (d ∪ e) U v = e ∧
      ∀ l ∈ V, bucket (d ∪ e) U l = bucket e U l := by
  have h₁ (p : ℕ) (hp : p ∈ d) := (bucket_mem.mp (hd hp)).2
  have h₂ (p : ℕ) (hp : p ∈ e) := (sel_mem.mp he).2.1 p hp
  have h₃ : bucket (d ∪ e) U v = d := by
    ext p
    simp only [bucket_mem,mem_union]
    grind
  refine ⟨h₃,?_,?_⟩
  · rw [h₃]
    ext p
    simp only [mem_sdiff,mem_union]
    grind
  intro l hl
  ext p
  simp only [bucket_mem,mem_union]
  grind

theorem select_add (hv : v ∉ V) (hd : d ∈ powersetCard (F v) (bucket S U v))
    (he : e ∈ selection S U F V) :
    d ∪ e ∈ selection S U F (insert v V) := by
  obtain ⟨hd,hc⟩ := mem_powersetCard.mp hd
  obtain ⟨h₁,_,h₂⟩ := split_buckets hv hd he
  obtain ⟨hs,hu,ht⟩ := sel_mem.mp he
  refine sel_mem.mpr ⟨union_subset (hd.trans (bsub ..)) hs,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with h|h
    · exact mem_insert.mpr (.inl (bucket_mem.mp (hd h)).2)
    exact mem_insert_of_mem (hu p h)
  intro l hl
  rcases mem_insert.mp hl with rfl|h
  · rwa [h₁]
  rw [h₂ l h,ht l h]


theorem select_parts (hv : v ∉ V) (hd : d ∈ selection S U F (insert v V)) :
    bucket d U v ∈ powersetCard (F v) (bucket S U v) ∧
      d \ bucket d U v ∈ selection S U F V := by
  obtain ⟨hs,hu,ht⟩ := sel_mem.mp hd
  refine ⟨mem_powersetCard.mpr ⟨filter_subset_filter _ hs,ht v (mem_insert_self ..)⟩,
    sel_mem.mpr ⟨sdiff_subset.trans hs,?_,?_⟩⟩
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    exact (mem_insert.mp (hu _ hp)).resolve_left (fun h => hp' (bucket_mem.mpr ⟨hp,h⟩))
  intro l hl
  rw [← ht l (mem_insert_of_mem hl)]
  congr 1
  ext p
  simp only [bucket_mem,mem_sdiff]
  grind

def elementary (S : Finset ℕ) (k : ℕ) (a : Input) :=
  ∑ d ∈ powersetCard k S, w a d

theorem select_step (hv : v ∉ V) (S : Finset ℕ) (U F : ℕ → ℕ) (a : Input) :
    ∑ d ∈ selection S U F (insert v V), w a d =
      elementary (bucket S U v) (F v) a * ∑ e ∈ selection S U F V, w a e := by
  rw [elementary,sum_mul_sum]
  symm
  rw [← sum_product' _ _ (fun d e => w a d * w a e)]
  refine sum_bij (fun x _ => x.1 ∪ x.2)
    (fun x hx => select_add hv (mem_product.mp hx).1 (mem_product.mp hx).2) ?_ ?_ ?_
  · intro x hx y hy h
    have h₁ := split_buckets hv (mem_powersetCard.mp (mem_product.mp hx).1).1 (mem_product.mp hx).2
    have h₂ := split_buckets hv (mem_powersetCard.mp (mem_product.mp hy).1).1 (mem_product.mp hy).2
    rw [h] at h₁
    exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.1.symm.trans h₂.2.1)
  · intro d hd
    exact ⟨(bucket d U v,d \ bucket d U v),mem_product.mpr (select_parts hv hd),
      union_sdiff_of_subset (bsub ..)⟩
  intro x hx
  have hh := split_buckets hv (mem_powersetCard.mp (mem_product.mp hx).1).1 (mem_product.mp hx).2
  have ht := prod_sdiff (f:=a) (bsub (x.1 ∪ x.2) U v)
  rw [hh.2.1,hh.1,mul_comm] at ht
  exact ht


theorem select_prod (S : Finset ℕ) (U F : ℕ → ℕ) (V : Finset ℕ) (a : Input) :
    ∑ d ∈ selection S U F V, w a d =
      ∏ v ∈ V, elementary (bucket S U v) (F v) a := by
  induction V using Finset.induction_on with
  | empty =>
    have he : selection S U F ∅ = {∅} := by
      ext d
      simp only [sel_mem,mem_singleton]
      exact ⟨fun h => eq_empty_iff_forall_notMem.mpr (fun p hp => notMem_empty _ (h.2.1 p hp)),fun h => by simp [h]⟩
    rw [he,sum_singleton,w,prod_empty,prod_empty]
  | @insert v V hv ih => rw [select_step hv,prod_insert hv,ih]

theorem profile_zero (hu : ∀ p ∈ d, U p ∈ V) (hv : v ∉ V) : profile U d v = 0 := by
  rw [profile,card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨he,h⟩ := bucket_mem.mp hp
  exact hv (h ▸ hu p he)

theorem group_eq (hu : ∀ p ∈ S, U p ∈ V) (hf : ∀ v ∉ V, F v = 0) :
    group S U F = selection S U F V := by
  ext d
  rw [group_mem,sel_mem]
  constructor
  · rintro ⟨hd,rfl⟩
    exact ⟨hd,fun p hp => hu _ (hd hp),fun _ _ => rfl⟩
  rintro ⟨hd,he,ht⟩
  refine ⟨hd,funext fun v => ?_⟩
  by_cases hv : v ∈ V
  · exact ht _ hv
  rw [profile_zero he hv,hf _ hv]

theorem shape_prod (h : F ∈ shapes n J k b) (a : Input) :
    ∑ d ∈ group (ground n) (slot n J k) F, w a d =
      ∏ v ∈ range (base n J), elementary (bucket (ground n) (slot n J k) v) (F v) a := by
  have hu := slot_lt (n:=n) (Subset.refl _) J k
  rw [← select_prod,group_eq (fun p hp => mem_range.mpr (hu p hp))]
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  have hs := mem_powerset.mp (mem_filter.mp (mem_filter.mp he).1).1
  exact fun _ hv => profile_zero (fun p hp => mem_range.mpr (hu p (hs hp))) hv

end
end Moments


end A262954
