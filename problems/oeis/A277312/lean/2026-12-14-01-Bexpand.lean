import Bkernel
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real ArithmeticFunction

def expanded (U : Finset ℕ) (m : ℕ) : Finset (Finset ℕ) :=
  ((carmichael m).primeFactors ∩ U).powerset.image fun s => m.primeFactors ∪ s

lemma expanded_bounds {U s : Finset ℕ} {m : ℕ} (hs : s ∈ expanded U m) :
    m.primeFactors ⊆ s ∧ s ⊆ m.primeFactors ∪ (carmichael m).primeFactors ∧
    s ⊆ m.primeFactors ∪ U := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  have h := mem_powerset.mp ht
  exact ⟨subset_union_left,union_subset_union (Subset.refl _) (h.trans inter_subset_left),
    union_subset_union (Subset.refl _) (h.trans inter_subset_right)⟩

lemma expanded_disjoint {A U : Finset ℕ} (ha : ∀ m ∈ A, Cyclic m) :
    (A : Set ℕ).PairwiseDisjoint (expanded U) := by
  intro m hm n hn hne
  apply disjoint_left.mpr
  intro s hsm hsn
  have h := expanded_bounds hsm
  have h' := expanded_bounds hsn
  exact hne ((ha m hm).unique (ha n hn) (h.1.trans h'.2.1) (h'.1.trans h.2.1))

lemma expanded_sum {m : ℕ} (hm : Cyclic m) (U : Finset ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ expanded U m, ∏ p ∈ s, f p =
      (∏ p ∈ m.primeFactors, f p) *
      ∏ p ∈ (carmichael m).primeFactors ∩ U, (1 + f p) := by
  let A := ((carmichael m).primeFactors ∩ U).powerset
  have hd (s : Finset ℕ) (hs : s ∈ A) : Disjoint m.primeFactors s :=
    hm.cop.disjoint_primeFactors.mono_right ((mem_powerset.mp hs).trans inter_subset_left)
  have hi : Set.InjOn (fun s => m.primeFactors ∪ s) (A : Set (Finset ℕ)) := by
    intro s hs t ht he
    dsimp only at he
    ext p
    by_cases hp : p ∈ m.primeFactors
    · simp [disjoint_left.mp (hd s hs) hp,disjoint_left.mp (hd t ht) hp]
    · have he' : p ∈ m.primeFactors ∪ s ↔ p ∈ m.primeFactors ∪ t := by rw [he]
      simpa [hp] using he'
  rw [expanded,sum_image hi,prod_one_add,mul_sum]
  exact sum_congr rfl fun s hs => prod_union (hd s hs)

lemma cyclic_weight {A U : Finset ℕ} (ha : ∀ m ∈ A, Cyclic m ∧ m.primeFactors ⊆ U)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ m ∈ A, (∏ p ∈ m.primeFactors, f p) *
      ∏ p ∈ (carmichael m).primeFactors ∩ U, (1 + f p)) ≤ ∏ p ∈ U, (1 + f p) := by
  have hsub : A.biUnion (expanded U) ⊆ U.powerset := by
    intro s hs
    obtain ⟨m,hm,hs⟩ := mem_biUnion.mp hs
    exact mem_powerset.mpr ((expanded_bounds hs).2.2.trans
      (union_subset (ha m hm).2 (Subset.refl _)))
  rw [prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
    prod_nonneg fun p _ => hf p))
  rw [sum_biUnion (expanded_disjoint fun m hm => (ha m hm).1)]
  exact le_of_eq (sum_congr rfl fun m hm => (expanded_sum (ha m hm).1 U f).symm)

#print axioms cyclic_weight
