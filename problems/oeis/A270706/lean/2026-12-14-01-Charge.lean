import Discrepancy
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def charge (E : Finset ℕ) (X Q d : ℕ) (s : Finset ℕ) :=
  ∑ u ∈ s.powerset, if d * ∏ p ∈ u, p ≤ Q then err E X (d * ∏ p ∈ u, p) else 0

lemma charge_nn (E : Finset ℕ) (X Q d : ℕ) (s : Finset ℕ) : 0 ≤ charge E X Q d s := by
  refine sum_nonneg fun _ _ => ?_
  split
  · exact abs_nonneg _
  · exact le_rfl

lemma charge_add {s : Finset ℕ} {p : ℕ} (hp : p ∉ s) (E : Finset ℕ) (X Q d : ℕ) :
    charge E X Q d (insert p s) = charge E X Q d s + charge E X Q (d*p) s := by
  have hn (u) (hu : u ∈ s.powerset) : p ∉ u := fun h => hp (mem_powerset.mp hu h)
  have hd : Disjoint s.powerset (s.powerset.image (insert p)) := by
    rw [disjoint_left]
    intro u hu he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact hn _ hu (mem_insert_self ..)
  have hi : Set.InjOn (insert p) (s.powerset : Set (Finset ℕ)) := by
    intro a ha b hb h
    simpa [hn _ ha,hn _ hb] using congrArg (fun u : Finset ℕ => u.erase p) h
  unfold charge
  rw [powerset_insert,sum_union hd,sum_image hi]
  congr 1
  exact sum_congr rfl fun u hu => by rw [prod_insert (hn u hu),mul_assoc]

lemma good_prod {s : Finset ℕ} (hs : admissible s) : Good (∏ p ∈ s, p) := by
  have hp (p) (h : p ∈ s) := (hs p h).1
  have hz : 0 < ∏ p ∈ s, p := prod_pos fun p h => (hp p h).pos
  constructor
  · induction s using Finset.induction_on with
    | empty => simp
    | @insert p s h ih =>
      have ha : admissible s := fun i hi => hs _ (mem_insert_of_mem hi)
      have h1 := hp p (mem_insert_self ..)
      have h2 := fun i hi => (ha i hi).1
      have h3 : 0 < ∏ i ∈ s, i := prod_pos fun i hi => (h2 i hi).pos
      rw [prod_insert h,Nat.squarefree_mul_iff]
      refine ⟨h1.coprime_iff_not_dvd.mpr ?_,h1.squarefree,ih ha h2 h3⟩
      intro he
      apply h
      rw [←Nat.primeFactors_prod h2]
      exact Nat.mem_primeFactors.mpr ⟨h1,he,h3.ne'⟩
  · intro p h hd
    apply (hs p ?_).2
    rw [←Nat.primeFactors_prod hp]
    exact Nat.mem_primeFactors.mpr ⟨h,hd,hz.ne'⟩

lemma charge_total {s : Finset ℕ} (hs : admissible s) (E : Finset ℕ) (X Q : ℕ) :
    charge E X Q 1 s ≤ total E X Q := by
  let w := s.powerset.filter (fun u => ∏ p ∈ u, p ≤ Q)
  let f := fun u : Finset ℕ => ∏ p ∈ u, p
  have ha (u) (hu : u ∈ w) : admissible u :=
    fun i hi => hs _ (mem_powerset.mp (mem_filter.mp hu).1 hi)
  have hi : Set.InjOn f w := by
    intro u hu v hv e
    have eq (a) (h : a ∈ w) : (f a).primeFactors = a :=
      Nat.primeFactors_prod fun i h1 => (ha a h i h1).1
    rw [←eq _ hu,e,eq _ hv]
  have sub : w.image f ⊆ moduli Q := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    exact mem_moduli.mpr ⟨good_prod (ha _ hu),(mem_filter.mp hu).2⟩
  have hh := sum_le_sum_of_subset_of_nonneg sub (f := err E X) (fun _ _ _ => abs_nonneg _)
  rw [sum_image hi] at hh
  simpa [charge,w,f,sum_filter,total] using hh


end
end A270706.Level
