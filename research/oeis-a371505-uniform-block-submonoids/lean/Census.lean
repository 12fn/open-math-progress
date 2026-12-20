import Shapes

namespace UBP
open Finset

/-- Subsets of the reduced shapes of weight k, with no comparable pair. -/
noncomputable def census (k : Nat) : Finset (Finset Shape) := by
  classical
  exact (types k).toFinset.powerset.filter (fun s =>
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b → apart a b = true)

theorem row_bit (a : Shape) (bs : List Shape) (i : Nat) (hi : i < bs.length) :
    (row a bs).testBit i = apart a bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    have h : row a (b::bs) = Nat.bit (apart a b) (row a bs) := by
      rw [row]
      cases apart a b <;> simp [Nat.bit, Nat.add_comm]
    rw [h]
    cases i with
    | zero => rw [Nat.testBit_bit_zero]; rfl
    | succ i =>
      rw [Nat.testBit_bit_succ]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem matrix_bit (p : List Shape) (i j : Nat) (h : i < j) (hj : j < p.length) :
    ((matrix p)[i]?.getD 0).testBit (j - (i+1)) = apart p[i] p[j] := by
  induction p generalizing i j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [matrix, List.getElem?_cons_zero, Option.getD_some, Nat.zero_add,
          Nat.add_sub_cancel, List.getElem_cons_zero, List.getElem_cons_succ]
        exact row_bit a as j (Nat.lt_of_succ_lt_succ hj)
      | succ i =>
        simp only [matrix, List.getElem?_cons_succ, List.getElem_cons_succ,
          Nat.succ_sub_succ_eq_sub]
        exact ih i j (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ hj)

theorem apart_symm (a b : Shape) : apart a b = apart b a := by
  simp [apart, Bool.or_comm]

def label (p : List Shape) (i : Nat) := p[i]?.getD []

theorem indices (p : List Shape) (s : Finset Nat) :
    s ∈ antichains (matrix p) ↔ s ⊆ range p.length ∧ Compatible (matrix p) s := by
  classical
  have h : (matrix p).length = p.length := by
    induction p <;> simp_all [matrix]
  simp [antichains, h]

theorem census_eq (k : Nat) (p : List Shape) (nd : p.Nodup) (hp : p.Perm (types k)) :
    (census k).card = (antichains (matrix p)).card := by
  classical
  have at_i {i} (h : i ∈ range p.length) : label p i = p[i]'(mem_range.mp h) := by
    simp [label, List.getElem?_eq_getElem (mem_range.mp h)]
  have inj {i j} (hi : i ∈ range p.length) (hj : j ∈ range p.length) :
      label p i = label p j ↔ i = j := by
    rw [at_i hi, at_i hj, nd.getElem_inj_iff]
  have all : (range p.length).image (label p) = (types k).toFinset := by
    ext a
    rw [mem_image, List.mem_toFinset, ← hp.mem_iff, List.mem_iff_getElem]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,mem_range.mp hi,(at_i hi).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,mem_range.mpr hi,at_i (mem_range.mpr hi)⟩
  have link {i j} (hi : i ∈ range p.length) (hj : j ∈ range p.length) (h : i < j) :
      ((matrix p)[i]?.getD 0).testBit (j-(i+1)) = apart (label p i) (label p j) := by
    rw [at_i hi, at_i hj, matrix_bit p i j h (mem_range.mp hj)]
  symm
  apply card_bij (fun s _ => s.image (label p))
  · intro s hs
    obtain ⟨bound,good⟩ := (indices p s).mp hs
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (all ▸ image_mono (label p) bound), ?_⟩
    intro a ha b hb hab
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rcases lt_trichotomy i j with lt|eq|gt
    · rw [← link (bound hi) (bound hj) lt]
      exact good _ hi _ hj lt
    · exact (hab (congrArg (label p) eq)).elim
    · rw [apart_symm, ← link (bound hj) (bound hi) gt]
      exact good _ hj _ hi gt
  · intro s hs t ht eq
    have bs := ((indices p s).mp hs).1
    have bt := ((indices p t).mp ht).1
    ext i
    constructor
    · intro hi
      have h := mem_image_of_mem (label p) hi
      rw [eq] at h
      obtain ⟨j,hj,e⟩ := mem_image.mp h
      rwa [← (inj (bt hj) (bs hi)).mp e]
    · intro hi
      have h := mem_image_of_mem (label p) hi
      rw [← eq] at h
      obtain ⟨j,hj,e⟩ := mem_image.mp h
      rwa [← (inj (bs hj) (bt hi)).mp e]
  · intro t ht
    obtain ⟨sub,good⟩ := mem_filter.mp ht
    rw [mem_powerset, ← all, subset_image_iff] at sub
    obtain ⟨s,bound,rfl⟩ := sub
    refine ⟨s, (indices p s).mpr ⟨bound,?_⟩, rfl⟩
    intro i hi j hj lt
    rw [link (bound hi) (bound hj) lt]
    exact good _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)
      (fun e => lt.ne ((inj (bound hi) (bound hj)).mp e))

end UBP
