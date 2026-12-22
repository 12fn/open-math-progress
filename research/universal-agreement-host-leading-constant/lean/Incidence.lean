import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Ordered incidences in §§3 and 5. A chain with n steps has n+1 edges. -/
namespace Placement
open Finset

abbrev Edges := ℕ → Finset ℕ

inductive Run (E : Edges) (r : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop where
  | one {x y} : y ∈ E x → Run E r x y 0
  | extend {x y i j n} : Run E r x y n → x < i → r y j → j ∈ E i → Run E r i j (n+1)

def Cap (E : Edges) (r : ℕ → ℕ → Prop) (p : ℕ) :=
  ∀ ⦃x y n⦄, Run E r x y n → n < p

lemma ranking {E : Edges} {r : ℕ → ℕ → Prop} {p : ℕ} (bound : Cap E r p) :
    ∃ f : ℕ → ℕ → ℕ, (∀ x y, y ∈ E x → f x y < p) ∧
      (∀ x y i j, y ∈ E x → j ∈ E i → x < i → r y j → f x y < f i j) := by
  classical
  let S (x y : ℕ) := (range p).filter (Run E r x y)
  let f (x y : ℕ) := (S x y).sup id
  have att (x y : ℕ) (h : y ∈ E x) : f x y ∈ S x y := by
    have single : Run E r x y 0 := .one h
    have ne : (S x y).Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (bound single),single⟩⟩
    obtain ⟨i, hi, eq⟩ := exists_mem_eq_sup _ ne id
    unfold f
    rw [eq]
    exact hi
  refine ⟨f, fun x y h => mem_range.mp (mem_filter.mp (att x y h)).1, ?_⟩
  intro x y i j h g xi yj
  have next := Run.extend (mem_filter.mp (att x y h)).2 xi yj g
  have mem : f x y + 1 ∈ S i j := mem_filter.mpr ⟨mem_range.mpr (bound next),next⟩
  exact Nat.lt_of_succ_le (le_sup (f := id) mem)

def Up (x y : ℕ) := x < y
def Down (x y : ℕ) := y < x

/-- The high-degree positions inject into pairs of ranks. -/
theorem highDegree {E : Edges} {p q : ℕ} (u : Cap E Up p) (v : Cap E Down q)
    (S : Finset ℕ) (h : ∀ i ∈ S, p < (E i).card) : S.card ≤ p*q := by
  classical
  obtain ⟨f,rf,uf⟩ := ranking u
  obtain ⟨g,rg,dg⟩ := ranking v
  have dup (i : ℕ) (hi : i ∈ S) :
      ∃ x y, x ∈ E i ∧ y ∈ E i ∧ x < y ∧ f i x = f i y := by
    by_contra missing
    apply (h i hi).not_ge
    rw [← card_range p]
    apply card_le_card_of_injOn (f i) (fun x hx => mem_range.mpr (rf i x hx))
    intro x hx y hy eq
    rcases lt_trichotomy x y with l|l|l
    · exact (missing ⟨x,y,hx,hy,l,eq⟩).elim
    · exact l
    · exact (missing ⟨y,x,hy,hx,l,eq.symm⟩).elim
  have allDup (i : ℕ) :
      ∃ x y, i ∈ S → x ∈ E i ∧ y ∈ E i ∧ x < y ∧ f i x = f i y := by
    by_cases hi : i ∈ S
    · obtain ⟨x,y,ok⟩ := dup i hi
      exact ⟨x,y,fun _ => ok⟩
    · exact ⟨0,0,fun e => (hi e).elim⟩
  choose x y hx using allDup
  let F (i : ℕ) := (f i (y i),g i (y i))
  have diff (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) : F i ≠ F j := by
    obtain ⟨a,b,c,d⟩ := hx i hi
    have b' := (hx j hj).2.1
    intro eq
    obtain ⟨e1,e2⟩ := Prod.mk.inj eq
    rcases lt_or_ge (x i) (y j) with l|l
    · exact (uf _ _ _ _ a b' lt l).ne (d.trans e1)
    · exact (dg _ _ _ _ b b' lt (lt_of_le_of_lt l c)).ne e2
  rw [← card_range p, ← card_range q, ← card_product]
  apply card_le_card_of_injOn F
  · intro i hi
    have mem := (hx i hi).2.1
    exact mem_product.mpr ⟨mem_range.mpr (rf i _ mem), mem_range.mpr (rg i _ mem)⟩
  · intro i hi j hj eq
    rcases lt_trichotomy i j with l|l|l
    · exact (diff i j hi hj l eq).elim
    · exact l
    · exact (diff j i hj hi l eq.symm).elim

#print axioms Placement.highDegree
end Placement

namespace Placement
open Finset

lemma unionBound {ι α : Type} [DecidableEq α] (I : Finset ι) (A : ι → Finset α)
    (b : ℕ) (each : ∀ i ∈ I, (A i).card ≤ b) :
    (I.biUnion A).card ≤ I.card * b := by
  have add := sum_le_card_nsmul I (fun i => (A i).card) b each
  exact card_biUnion_le.trans add

/-- T is a subset of a single position avoiding all the specified incidences.
P enumerates paths, S the eligible positions, E path position the set of
incident part indices, and part gives the leaves of that part. -/
theorem prune {α : Type} [DecidableEq α] (P S : Finset ℕ) (E : ℕ → Edges)
    (part : ℕ → ℕ → Finset α) (labels : ℕ → Finset α) (p q D L : ℕ)
    (up : ∀ a ∈ P, Cap (E a) Up p) (down : ∀ a ∈ P, Cap (E a) Down q)
    (many : P.card * (p*q) < S.card)
    (cap : ∀ i ∈ S, ∀ a ∈ P, ∀ y ∈ E a i, ((labels i) ∩ part a y).card ≤ D)
    (mass : ∀ i ∈ S, L + P.card * (p*D) ≤ (labels i).card) :
    ∃ i ∈ S, ∃ T ⊆ labels i, L ≤ T.card ∧
       ∀ a ∈ P, ∀ y ∈ E a i, Disjoint T (part a y) := by
  classical
  let bad (a : ℕ) := S.filter (fun i => p < (E a i).card)
  have bound (a : ℕ) (ha : a ∈ P) : (bad a).card ≤ p*q :=
    highDegree (up a ha) (down a ha) _ (fun _ hi => (mem_filter.mp hi).2)
  have exc := unionBound P bad (p*q) bound
  have ex : ∃ i ∈ S, i ∉ P.biUnion bad := by
    by_contra! miss
    exact many.not_ge ((card_le_card (show S ⊆ P.biUnion bad from fun i hi => miss i hi)).trans exc)
  obtain ⟨i,hi,few⟩ := ex
  let drop (a : ℕ) := (E a i).biUnion (fun y => labels i ∩ part a y)
  have cut (a : ℕ) (ha : a ∈ P) : (drop a).card ≤ p*D := by
    have count : (E a i).card ≤ p := le_of_not_gt (fun h =>
      few (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hi,h⟩⟩))
    exact (unionBound (E a i) _ D (cap i hi a ha)).trans (Nat.mul_le_mul_right D count)
  refine ⟨i,hi,labels i \ P.biUnion drop,sdiff_subset,?_,?_⟩
  · have tot := card_le_card_sdiff_add_card (s := labels i) (t := P.biUnion drop)
    have h := mass i hi
    have b := unionBound P drop (p*D) cut
    omega
  intro a ha y hy
  apply disjoint_left.mpr
  intro z hz hm
  obtain ⟨h,g⟩ := mem_sdiff.mp hz
  exact g (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨h,hm⟩⟩⟩)

#print axioms Placement.prune
end Placement
