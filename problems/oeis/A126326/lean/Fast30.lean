import Mathlib

/-!
# OEIS A126326: least number not a subset sum, subset product or power of earlier terms

Source: https://oeis.org/A126326
Credit: Sudharsan Rajendiran

A126326: a(1) = 1; for n > 1, a(n) is the smallest number which is not a sum or product or power
of any subset of the numbers a(1), ..., a(n-1). Colin Barker conjectured (Jun 21 2019) the g.f.
`x(1 - x)(1 + 3x + 6x^2 + 11x^3 + 10x^4 + 15x^5 + 6x^6 + 4x^7 + 10x^8 + 166x^10 + 52x^11
+ 236x^12 - 236x^13 - 210x^14) / (1 - 2x^2 - 4x^4 + 2x^6)` and the recurrence
`a(n) = 2a(n-2) + 4a(n-4) - 2a(n-6)` for `n > 16`. We state both, the g.f. as an identity of
formal power series over `ℚ` with the denominator multiplied across (offset 1, so the coefficient
of `x^0` is taken to be 0).

Conventions (chosen reading, as in the entry's example for a(4)): a positive integer `m` is
excluded if it is the sum of a nonempty subset of the earlier terms, the product of a nonempty
subset of the earlier terms, or a power `x^k` (`k ≥ 2`) of a single earlier term `x`. This reading
reproduces the first 25 listed terms (checked numerically; the reading where powers of subset products
are also excluded gives the same terms there).
-/

namespace OMA.S_oeis_a126326

/-- `m` is a nonempty subset sum, a nonempty subset product, or a power `x^k` (`k ≥ 2`) of an
element `x` of `L`. -/
def Covered (L : List ℕ) (m : ℕ) : Prop :=
  (∃ s ⊆ L.toFinset, s.Nonempty ∧ (∑ x ∈ s, x = m ∨ ∏ x ∈ s, x = m)) ∨
    ∃ x ∈ L, ∃ k : ℕ, 2 ≤ k ∧ x ^ k = m

/-- The smallest positive integer not covered by the list `L`. -/
noncomputable def next (L : List ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ ¬ Covered L m}

/-- `terms k` is the list `[a(1), ..., a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => terms k ++ [next (terms k)]

/-- A126326(n) for `n ≥ 1` (offset 1); the value at `n = 0` is a junk value. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0


end OMA.S_oeis_a126326


namespace A126326Certificate

def InIntervals (n : ℕ) : List (ℕ × ℕ) → Prop
  | [] => False
  | (a,b) :: rest => (a ≤ n ∧ n ≤ b) ∨ InIntervals n rest

instance (n : ℕ) (xs : List (ℕ × ℕ)) : Decidable (InIntervals n xs) := by
  induction xs with
  | nil => exact inferInstanceAs (Decidable False)
  | cons ab xs ih => exact inferInstanceAs (Decidable ((ab.1 ≤ n ∧ n ≤ ab.2) ∨ InIntervals n xs))

def insertInterval (a b : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(a,b)]
  | (c,d)::rest =>
    if b+1<c then (a,b)::(c,d)::rest
    else if d+1<a then (c,d)::insertInterval a b rest
    else insertInterval (min a c) (max b d) rest

theorem in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (insertInterval a b xs) ↔ (a ≤ n ∧ n ≤ b) ∨ InIntervals n xs := by
  induction xs generalizing a b with
  | nil => simp [insertInterval, InIntervals]
  | cons cd xs ih =>
    rcases cd with ⟨c,d⟩
    simp only [insertInterval]
    split_ifs with h₁ h₂
    · rfl
    · simp only [InIntervals, ih]
      tauto
    · simp only [ih, InIntervals, min_le_iff, le_max_iff]
      by_cases hn : InIntervals n xs <;> simp [hn] <;> omega

def unionIntervals : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys
  | (a,b)::xs, ys => insertInterval a b (unionIntervals xs ys)

theorem in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionIntervals xs ys) ↔ InIntervals n xs ∨ InIntervals n ys := by
  induction xs with
  | nil => simp [unionIntervals, InIntervals]
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp only [unionIntervals, in_insertInterval, ih, InIntervals]
    tauto

def mergeSorted : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | fuel+1, x::xs, y::ys =>
    if x.1 ≤ y.1 then x::mergeSorted fuel xs (y::ys)
    else y::mergeSorted fuel (x::xs) ys

theorem in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (xs++ys) ↔ InIntervals n xs ∨ InIntervals n ys := by
  induction xs with
  | nil => simp [InIntervals]
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp only [List.cons_append, InIntervals, ih]
    tauto

theorem in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (mergeSorted fuel xs ys) ↔ InIntervals n xs ∨ InIntervals n ys := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp [mergeSorted, InIntervals, in_append, or_assoc]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeSorted, InIntervals]
    | cons ab xs =>
      cases ys with
      | nil => simp [mergeSorted, InIntervals]
      | cons cd ys =>
        rcases ab with ⟨a,b⟩
        rcases cd with ⟨c,d⟩
        simp only [mergeSorted]
        split_ifs <;> simp only [InIntervals, ih] <;> tauto

def unionFast (xs ys : List (ℕ × ℕ)) :=
  unionIntervals (mergeSorted (xs.length+ys.length) xs ys) []

theorem in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionFast xs ys) ↔ InIntervals n xs ∨ InIntervals n ys := by
  simp [unionFast, in_unionIntervals, in_mergeSorted, InIntervals]

def shiftIntervals (x : ℕ) (xs : List (ℕ × ℕ)) := xs.map fun (a,b) => (x+a,x+b)

theorem in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (shiftIntervals x xs) ↔ x ≤ n ∧ InIntervals (n-x) xs := by
  induction xs with
  | nil => simp [shiftIntervals, InIntervals]
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp only [shiftIntervals, List.map_cons, InIntervals] at *
    rw [ih]
    by_cases hn : InIntervals (n-x) xs <;> simp [hn] <;> omega

def SumReach (S : Finset ℕ) (n : ℕ) : Prop := ∃ T ⊆ S, ∑ t ∈ T, t = n

theorem sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
    SumReach (insert x S) n ↔ SumReach S n ∨ (x ≤ n ∧ SumReach S (n-x)) := by
  constructor
  · rintro ⟨T,hT,he⟩
    by_cases h : x ∈ T
    · right
      have hh := Finset.add_sum_erase T (fun t : ℕ => t) h
      rw [he] at hh
      exact ⟨by omega, T.erase x, Finset.subset_insert_iff.mp hT, by omega⟩
    · exact Or.inl ⟨T, (Finset.subset_insert_iff_of_notMem h).mp hT, he⟩
  · rintro (⟨T,hT,he⟩ | ⟨hxn,T,hT,he⟩)
    · exact ⟨T, hT.trans (Finset.subset_insert x S), he⟩
    · refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
      rw [Finset.sum_insert (fun h => hx (hT h)), he]
      omega

theorem interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
    (hS : ∀ n, SumReach S n ↔ InIntervals n xs) (x : ℕ) (hx : x ∉ S) :
    ∀ n, SumReach (insert x S) n ↔
      InIntervals n (unionFast xs (shiftIntervals x xs)) := by
  intro n
  rw [sumReach_insert S x n hx, in_unionFast, in_shiftIntervals, hS, hS]

end A126326Certificate
namespace A126326Certificate
open OMA.S_oeis_a126326

def divisorsIn (L : List ℕ) (n : ℕ) : Finset ℕ := L.toFinset.filter (fun x => x ∣ n)

theorem product_ne_of_divisors_bound (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hbound : ∏ x ∈ divisorsIn L n, x < n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n := by
  intro S hS he
  have hsub : S ⊆ divisorsIn L n := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨hS hx, ?_⟩
    rw [← he]
    exact Finset.dvd_prod_of_mem id hx
  have hle : (∏ x ∈ S, x) ≤ ∏ x ∈ divisorsIn L n, x :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (by intros; omega)
      (by
        intro x hx _
        exact hpos x (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1))
  omega

theorem power_ne_of_divMaxPow (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) :
    ∀ x ∈ L, ∀ k : ℕ, x ^ k ≠ n := by
  intro x hx k he
  apply hrem x hx
  rw [← he, Nat.divMaxPow_base_pow (by have := hpos x hx; omega)]

theorem cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (h : SumReach L.toFinset n) : Covered L n := by
  rcases h with ⟨S,hS,he⟩
  refine Or.inl ⟨S,hS,?_,Or.inl he⟩
  by_contra hs
  have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
  simp [this] at he
  omega

theorem cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ)
    (hs : S ⊆ L.toFinset) (hne : S.Nonempty) (he : ∏ x ∈ S, x = n) :
    Covered L n := Or.inl ⟨S,hs,hne,Or.inr he⟩

theorem next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (hnot : ¬ Covered L n) (hbelow : ∀ m, 0 < m → m < n → Covered L m) :
    OMA.S_oeis_a126326.next L = n := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hn,hnot⟩,?_⟩
  intro m hm
  by_contra h
  exact hm.2 (hbelow m hm.1 (by omega))

theorem next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 0 < n) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n)
    (hbelow : ∀ m, 0 < m → m < n → ¬ InIntervals m xs → Covered L m) :
    OMA.S_oeis_a126326.next L = n := by
  apply next_eq L n hn
  · rintro (⟨S,hS',hne,hs | hp⟩ | ⟨x,hx,k,hk,hpow'⟩)
    · exact hmiss ((hS n).mp ⟨S,hS',hs⟩)
    · exact hprod S hS' hp
    · exact hpow x hx k hpow'
  · intro m hm hmn
    by_cases h : InIntervals m xs
    · exact cover_of_sumReach L m hm ((hS m).mpr h)
    · exact hbelow m hm hmn h


def singletonIntervals (G : List ℕ) : List (ℕ × ℕ) := G.map fun g => (g,g)

theorem in_singletonIntervals (G : List ℕ) (n : ℕ) :
    InIntervals n (singletonIntervals G) ↔ n ∈ G := by
  induction G with
  | nil => simp [singletonIntervals, InIntervals]
  | cons g G ih =>
    simp only [singletonIntervals, List.map_cons, InIntervals, List.mem_cons] at *
    rw [ih]
    by_cases h : n ∈ G <;> simp [h] <;> omega

def fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ) : Prop :=
  match unionFast xs (singletonIntervals G) with
  | [] => False
  | (a,b)::_ => a = 0 ∧ n ≤ b+1

instance (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ) : Decidable (fillsBelow xs G n) := by
  unfold fillsBelow
  split <;> infer_instance

theorem mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
    (h : fillsBelow xs G n) (hm : m < n) (hnot : ¬InIntervals m xs) : m ∈ G := by
  have hi : InIntervals m (unionFast xs (singletonIntervals G)) := by
    unfold fillsBelow at h
    split at h
    · contradiction
    · rename_i a b rest he
      rw [he]
      exact Or.inl ⟨by omega, by omega⟩
  rcases (in_unionFast xs (singletonIntervals G) m).mp hi with hi | hi
  · contradiction
  · exact (in_singletonIntervals G m).mp hi

def simpleGap (L : List ℕ) (n : ℕ) : Prop :=
  (n = 4 ∧ 2 ∈ L) ∨
  (∃ x ∈ L, x ≠ 2 ∧ n = 2*x ∧ 2 ∈ L) ∨
  (n = 350 ∧ 2 ∈ L ∧ 5 ∈ L ∧ 35 ∈ L)

instance (L : List ℕ) (n : ℕ) : Decidable (simpleGap L n) := by
  unfold simpleGap
  infer_instance

theorem simpleGap_covered (L : List ℕ) (n : ℕ) (h : simpleGap L n) : Covered L n := by
  rcases h with ⟨rfl,h2⟩ | ⟨x,hx,hne,rfl,h2⟩ | ⟨rfl,h2,h5,h35⟩
  · exact Or.inr ⟨2,h2,2,by decide,by decide⟩
  · apply cover_product L {2,x} (2*x)
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, List.mem_toFinset] using And.intro h2 hx
    · simp
    · simp [Finset.prod_pair (Ne.symm hne)]
  · apply cover_product L {2,5,35} 350
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, List.mem_toFinset] using And.intro h2 (And.intro h5 h35)
    · simp
    · decide

theorem product_ne_of_subsets (L : List ℕ) (n : ℕ)
    (h : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n := by
  intro S hS he
  apply h S _ he
  apply Finset.mem_powerset.mpr
  intro x hx
  refine Finset.mem_filter.mpr ⟨hS hx, ?_⟩
  rw [← he]
  exact Finset.dvd_prod_of_mem id hx

def stripCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, b, n => if n = 1 then false else if n % b = 0 then stripCheck fuel b (n/b) else true

theorem stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : stripCheck fuel b (b^k) = false := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    cases k with
    | zero => simp [stripCheck]
    | succ k =>
      simp only [stripCheck]
      split_ifs with h hmod
      · rfl
      · simp [pow_succ, Nat.mul_div_left, hb, ih]
      · simp [pow_succ] at hmod

theorem power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n)
    (hpos : ∀ x ∈ L, 0 < x)
    (hcheck : ∀ x ∈ L, x = 1 ∨ stripCheck fuel x n = true) :
    ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n := by
  intro x hx k he
  rcases hcheck x hx with rfl | h
  · simp at he
    omega
  · rw [← he, stripCheck_pow fuel x k (hpos x hx)] at h
    contradiction

theorem next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n := by
  apply next_eq_of_intervals L xs n hS (by omega) hmiss
    (product_ne_of_subsets L n hprod) (power_ne_of_stripCheck L n _ hn hpos hpow)
  intro m hm hmn hnot
  exact simpleGap_covered L m (hgaps m (mem_gap_of_fillsBelow xs G n m hfill hmn hnot))

theorem intervals_initial : ∀ m, SumReach ([1] : List ℕ).toFinset m ↔
    InIntervals m [(0,1)] := by
  have h0 : ∀ m, SumReach ∅ m ↔ InIntervals m [(0,0)] := by
    intro m
    simp [SumReach, InIntervals]
    omega
  have h := interval_step ∅ [(0,0)] h0 1 (by simp)
  have he : unionFast [(0,0)] (shiftIntervals 1 [(0,0)]) = [(0,1)] := by decide
  simpa [he] using h

def listSet (L : List ℕ) (h : L.Nodup) : Finset ℕ := ⟨L, Multiset.coe_nodup.mpr h⟩

theorem listSet_eq (L : List ℕ) (h : L.Nodup) : listSet L h = L.toFinset := by
  ext x
  simp [listSet]

theorem simpleGap_mono (L M : List ℕ) (hsub : ∀ x ∈ L, x ∈ M) (n : ℕ)
    (h : simpleGap L n) : simpleGap M n := by
  rcases h with ⟨hn,h2⟩ | ⟨x,hx,hne,hn,h2⟩ | ⟨hn,h2,h5,h35⟩
  · exact Or.inl ⟨hn,hsub 2 h2⟩
  · exact Or.inr (Or.inl ⟨x,hsub x hx,hne,hn,hsub 2 h2⟩)
  · exact Or.inr (Or.inr ⟨hn,hsub 2 h2,hsub 5 h5,hsub 35 h35⟩)

theorem next_cert_set (L : List ℕ) (S : Finset ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (heq : S = L.toFinset) (hS : ∀ m, SumReach S m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ T ∈ (S.filter (fun x => x ∣ n)).powerset, ∏ x ∈ T, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n := by
  subst S
  exact next_cert L xs G n hS hn hpos hmiss hprod hpow hgaps hfill

end A126326Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A126326Certificate
open OMA.S_oeis_a126326

def prefix1 : List ℕ := [1]
theorem nd1 : prefix1.Nodup := by decide
def set1 := listSet prefix1 nd1
theorem set_eq1 : set1 = prefix1.toFinset := listSet_eq prefix1 nd1
def intervals1 : List (ℕ × ℕ) := [(0,1)]
theorem sums1 : ∀ m, SumReach set1 m ↔ InIntervals m intervals1 := by
  rw [set_eq1]
  exact intervals_initial
theorem terms1 : terms 0 = prefix1 := rfl
theorem value1 : a 1 = 1 := rfl

def prefix2 : List ℕ := [1,2]
theorem nd2 : prefix2.Nodup :=
  List.Nodup.concat (show 2 ∉ prefix1 by decide +kernel) nd1
def set2 := listSet prefix2 nd2
theorem set_eq2 : set2 = prefix2.toFinset := listSet_eq prefix2 nd2
theorem sub2 : ∀ x ∈ prefix1, x ∈ prefix2 := by
  intro x hx
  change x ∈ prefix1 ++ [2]
  exact List.mem_append_left _ hx
def intervals2 : List (ℕ × ℕ) := [(0,3)]
theorem gaps2 : ∀ g ∈ ([] : List ℕ), simpleGap prefix1 g := by
  simp

theorem next2 : OMA.S_oeis_a126326.next prefix1 = 2 := by
  exact next_cert_set prefix1 set1 intervals1 [] 2 set_eq1 sums1
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps2 (by decide +kernel)
theorem terms2 : terms 1 = prefix2 := by
  change terms 0 ++ [OMA.S_oeis_a126326.next (terms 0)] = prefix2
  rw [terms1,next2]
  rfl
theorem value2 : a 2 = 2 := by
  change (terms 1).getLastD 0 = 2
  rw [terms2]
  rfl
theorem sums2 : ∀ m, SumReach set2 m ↔ InIntervals m intervals2 := by
  have h := interval_step set1 intervals1 sums1 2 (by decide +kernel)
  have he : unionFast intervals1 (shiftIntervals 2 intervals1) = intervals2 := by decide +kernel
  have hp : set2 = insert 2 set1 := by
    rw [set_eq2,set_eq1]
    change (prefix1 ++ [2]).toFinset = insert 2 prefix1.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix3 : List ℕ := [1,2,5]
theorem nd3 : prefix3.Nodup :=
  List.Nodup.concat (show 5 ∉ prefix2 by decide +kernel) nd2
def set3 := listSet prefix3 nd3
theorem set_eq3 : set3 = prefix3.toFinset := listSet_eq prefix3 nd3
theorem sub3 : ∀ x ∈ prefix2, x ∈ prefix3 := by
  intro x hx
  change x ∈ prefix2 ++ [5]
  exact List.mem_append_left _ hx
def intervals3 : List (ℕ × ℕ) := [(0,3),(5,8)]
theorem gaps3 : ∀ g ∈ ([4] : List ℕ), simpleGap prefix2 g := by
  intro g hg
  change g ∈ ([] : List ℕ) ++ [4] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub2 g (gaps2 g hg)
  · have he : g = 4 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next3 : OMA.S_oeis_a126326.next prefix2 = 5 := by
  exact next_cert_set prefix2 set2 intervals2 [4] 5 set_eq2 sums2
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps3 (by decide +kernel)
theorem terms3 : terms 2 = prefix3 := by
  change terms 1 ++ [OMA.S_oeis_a126326.next (terms 1)] = prefix3
  rw [terms2,next3]
  rfl
theorem value3 : a 3 = 5 := by
  change (terms 2).getLastD 0 = 5
  rw [terms3]
  rfl
theorem sums3 : ∀ m, SumReach set3 m ↔ InIntervals m intervals3 := by
  have h := interval_step set2 intervals2 sums2 5 (by decide +kernel)
  have he : unionFast intervals2 (shiftIntervals 5 intervals2) = intervals3 := by decide +kernel
  have hp : set3 = insert 5 set2 := by
    rw [set_eq3,set_eq2]
    change (prefix2 ++ [5]).toFinset = insert 5 prefix2.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix4 : List ℕ := [1,2,5,9]
theorem nd4 : prefix4.Nodup :=
  List.Nodup.concat (show 9 ∉ prefix3 by decide +kernel) nd3
def set4 := listSet prefix4 nd4
theorem set_eq4 : set4 = prefix4.toFinset := listSet_eq prefix4 nd4
theorem sub4 : ∀ x ∈ prefix3, x ∈ prefix4 := by
  intro x hx
  change x ∈ prefix3 ++ [9]
  exact List.mem_append_left _ hx
def intervals4 : List (ℕ × ℕ) := [(0,3),(5,12),(14,17)]
theorem gaps4 : ∀ g ∈ ([4] : List ℕ), simpleGap prefix3 g := by
  exact fun g hg => simpleGap_mono _ _ sub3 g (gaps3 g hg)

theorem next4 : OMA.S_oeis_a126326.next prefix3 = 9 := by
  exact next_cert_set prefix3 set3 intervals3 [4] 9 set_eq3 sums3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps4 (by decide +kernel)
theorem terms4 : terms 3 = prefix4 := by
  change terms 2 ++ [OMA.S_oeis_a126326.next (terms 2)] = prefix4
  rw [terms3,next4]
  rfl
theorem value4 : a 4 = 9 := by
  change (terms 3).getLastD 0 = 9
  rw [terms4]
  rfl
theorem sums4 : ∀ m, SumReach set4 m ↔ InIntervals m intervals4 := by
  have h := interval_step set3 intervals3 sums3 9 (by decide +kernel)
  have he : unionFast intervals3 (shiftIntervals 9 intervals3) = intervals4 := by decide +kernel
  have hp : set4 = insert 9 set3 := by
    rw [set_eq4,set_eq3]
    change (prefix3 ++ [9]).toFinset = insert 9 prefix3.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix5 : List ℕ := [1,2,5,9,13]
theorem nd5 : prefix5.Nodup :=
  List.Nodup.concat (show 13 ∉ prefix4 by decide +kernel) nd4
def set5 := listSet prefix5 nd5
theorem set_eq5 : set5 = prefix5.toFinset := listSet_eq prefix5 nd5
theorem sub5 : ∀ x ∈ prefix4, x ∈ prefix5 := by
  intro x hx
  change x ∈ prefix4 ++ [13]
  exact List.mem_append_left _ hx
def intervals5 : List (ℕ × ℕ) := [(0,3),(5,25),(27,30)]
theorem gaps5 : ∀ g ∈ ([4] : List ℕ), simpleGap prefix4 g := by
  exact fun g hg => simpleGap_mono _ _ sub4 g (gaps4 g hg)

theorem next5 : OMA.S_oeis_a126326.next prefix4 = 13 := by
  exact next_cert_set prefix4 set4 intervals4 [4] 13 set_eq4 sums4
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps5 (by decide +kernel)
theorem terms5 : terms 4 = prefix5 := by
  change terms 3 ++ [OMA.S_oeis_a126326.next (terms 3)] = prefix5
  rw [terms4,next5]
  rfl
theorem value5 : a 5 = 13 := by
  change (terms 4).getLastD 0 = 13
  rw [terms5]
  rfl
theorem sums5 : ∀ m, SumReach set5 m ↔ InIntervals m intervals5 := by
  have h := interval_step set4 intervals4 sums4 13 (by decide +kernel)
  have he : unionFast intervals4 (shiftIntervals 13 intervals4) = intervals5 := by decide +kernel
  have hp : set5 = insert 13 set4 := by
    rw [set_eq5,set_eq4]
    change (prefix4 ++ [13]).toFinset = insert 13 prefix4.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix6 : List ℕ := [1,2,5,9,13,31]
theorem nd6 : prefix6.Nodup :=
  List.Nodup.concat (show 31 ∉ prefix5 by decide +kernel) nd5
def set6 := listSet prefix6 nd6
theorem set_eq6 : set6 = prefix6.toFinset := listSet_eq prefix6 nd6
theorem sub6 : ∀ x ∈ prefix5, x ∈ prefix6 := by
  intro x hx
  change x ∈ prefix5 ++ [31]
  exact List.mem_append_left _ hx
def intervals6 : List (ℕ × ℕ) := [(0,3),(5,25),(27,34),(36,56),(58,61)]
theorem gaps6 : ∀ g ∈ ([4,26] : List ℕ), simpleGap prefix5 g := by
  intro g hg
  change g ∈ ([4] : List ℕ) ++ [26] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub5 g (gaps5 g hg)
  · have he : g = 26 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next6 : OMA.S_oeis_a126326.next prefix5 = 31 := by
  exact next_cert_set prefix5 set5 intervals5 [4,26] 31 set_eq5 sums5
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps6 (by decide +kernel)
theorem terms6 : terms 5 = prefix6 := by
  change terms 4 ++ [OMA.S_oeis_a126326.next (terms 4)] = prefix6
  rw [terms5,next6]
  rfl
theorem value6 : a 6 = 31 := by
  change (terms 5).getLastD 0 = 31
  rw [terms6]
  rfl
theorem sums6 : ∀ m, SumReach set6 m ↔ InIntervals m intervals6 := by
  have h := interval_step set5 intervals5 sums5 31 (by decide +kernel)
  have he : unionFast intervals5 (shiftIntervals 31 intervals5) = intervals6 := by decide +kernel
  have hp : set6 = insert 31 set5 := by
    rw [set_eq6,set_eq5]
    change (prefix5 ++ [31]).toFinset = insert 31 prefix5.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix7 : List ℕ := [1,2,5,9,13,31,35]
theorem nd7 : prefix7.Nodup :=
  List.Nodup.concat (show 35 ∉ prefix6 by decide +kernel) nd6
def set7 := listSet prefix7 nd7
theorem set_eq7 : set7 = prefix7.toFinset := listSet_eq prefix7 nd7
theorem sub7 : ∀ x ∈ prefix6, x ∈ prefix7 := by
  intro x hx
  change x ∈ prefix6 ++ [35]
  exact List.mem_append_left _ hx
def intervals7 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,91),(93,96)]
theorem gaps7 : ∀ g ∈ ([4,26] : List ℕ), simpleGap prefix6 g := by
  exact fun g hg => simpleGap_mono _ _ sub6 g (gaps6 g hg)

theorem next7 : OMA.S_oeis_a126326.next prefix6 = 35 := by
  exact next_cert_set prefix6 set6 intervals6 [4,26] 35 set_eq6 sums6
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps7 (by decide +kernel)
theorem terms7 : terms 6 = prefix7 := by
  change terms 5 ++ [OMA.S_oeis_a126326.next (terms 5)] = prefix7
  rw [terms6,next7]
  rfl
theorem value7 : a 7 = 35 := by
  change (terms 6).getLastD 0 = 35
  rw [terms7]
  rfl
theorem sums7 : ∀ m, SumReach set7 m ↔ InIntervals m intervals7 := by
  have h := interval_step set6 intervals6 sums6 35 (by decide +kernel)
  have he : unionFast intervals6 (shiftIntervals 35 intervals6) = intervals7 := by decide +kernel
  have hp : set7 = insert 35 set6 := by
    rw [set_eq7,set_eq6]
    change (prefix6 ++ [35]).toFinset = insert 35 prefix6.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix8 : List ℕ := [1,2,5,9,13,31,35,92]
theorem nd8 : prefix8.Nodup :=
  List.Nodup.concat (show 92 ∉ prefix7 by decide +kernel) nd7
def set8 := listSet prefix8 nd8
theorem set_eq8 : set8 = prefix8.toFinset := listSet_eq prefix8 nd8
theorem sub8 : ∀ x ∈ prefix7, x ∈ prefix8 := by
  intro x hx
  change x ∈ prefix7 ++ [92]
  exact List.mem_append_left _ hx
def intervals8 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,117),(119,161),(163,183),(185,188)]
theorem gaps8 : ∀ g ∈ ([4,26,70] : List ℕ), simpleGap prefix7 g := by
  intro g hg
  change g ∈ ([4,26] : List ℕ) ++ [70] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub7 g (gaps7 g hg)
  · have he : g = 70 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next8 : OMA.S_oeis_a126326.next prefix7 = 92 := by
  exact next_cert_set prefix7 set7 intervals7 [4,26,70] 92 set_eq7 sums7
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps8 (by decide +kernel)
theorem terms8 : terms 7 = prefix8 := by
  change terms 6 ++ [OMA.S_oeis_a126326.next (terms 6)] = prefix8
  rw [terms7,next8]
  rfl
theorem value8 : a 8 = 92 := by
  change (terms 7).getLastD 0 = 92
  rw [terms8]
  rfl
theorem sums8 : ∀ m, SumReach set8 m ↔ InIntervals m intervals8 := by
  have h := interval_step set7 intervals7 sums7 92 (by decide +kernel)
  have he : unionFast intervals7 (shiftIntervals 92 intervals7) = intervals8 := by decide +kernel
  have hp : set8 = insert 92 set7 := by
    rw [set_eq8,set_eq7]
    change (prefix7 ++ [92]).toFinset = insert 92 prefix7.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix9 : List ℕ := [1,2,5,9,13,31,35,92,118]
theorem nd9 : prefix9.Nodup :=
  List.Nodup.concat (show 118 ∉ prefix8 by decide +kernel) nd8
def set9 := listSet prefix9 nd9
theorem set_eq9 : set9 = prefix9.toFinset := listSet_eq prefix9 nd9
theorem sub9 : ∀ x ∈ prefix8, x ∈ prefix9 := by
  intro x hx
  change x ∈ prefix8 ++ [118]
  exact List.mem_append_left _ hx
def intervals9 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,279),(281,301),(303,306)]
theorem gaps9 : ∀ g ∈ ([4,26,70] : List ℕ), simpleGap prefix8 g := by
  exact fun g hg => simpleGap_mono _ _ sub8 g (gaps8 g hg)

theorem next9 : OMA.S_oeis_a126326.next prefix8 = 118 := by
  exact next_cert_set prefix8 set8 intervals8 [4,26,70] 118 set_eq8 sums8
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps9 (by decide +kernel)
theorem terms9 : terms 8 = prefix9 := by
  change terms 7 ++ [OMA.S_oeis_a126326.next (terms 7)] = prefix9
  rw [terms8,next9]
  rfl
theorem value9 : a 9 = 118 := by
  change (terms 8).getLastD 0 = 118
  rw [terms9]
  rfl
theorem sums9 : ∀ m, SumReach set9 m ↔ InIntervals m intervals9 := by
  have h := interval_step set8 intervals8 sums8 118 (by decide +kernel)
  have he : unionFast intervals8 (shiftIntervals 118 intervals8) = intervals9 := by decide +kernel
  have hp : set9 = insert 118 set8 := by
    rw [set_eq9,set_eq8]
    change (prefix8 ++ [118]).toFinset = insert 118 prefix8.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix10 : List ℕ := [1,2,5,9,13,31,35,92,118,280]
theorem nd10 : prefix10.Nodup :=
  List.Nodup.concat (show 280 ∉ prefix9 by decide +kernel) nd9
def set10 := listSet prefix10 nd10
theorem set_eq10 : set10 = prefix10.toFinset := listSet_eq prefix10 nd10
theorem sub10 : ∀ x ∈ prefix9, x ∈ prefix10 := by
  intro x hx
  change x ∈ prefix9 ++ [280]
  exact List.mem_append_left _ hx
def intervals10 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,515),(517,559),(561,581),(583,586)]
theorem gaps10 : ∀ g ∈ ([4,26,70,236] : List ℕ), simpleGap prefix9 g := by
  intro g hg
  change g ∈ ([4,26,70] : List ℕ) ++ [236] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub9 g (gaps9 g hg)
  · have he : g = 236 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next10 : OMA.S_oeis_a126326.next prefix9 = 280 := by
  exact next_cert_set prefix9 set9 intervals9 [4,26,70,236] 280 set_eq9 sums9
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps10 (by decide +kernel)
theorem terms10 : terms 9 = prefix10 := by
  change terms 8 ++ [OMA.S_oeis_a126326.next (terms 8)] = prefix10
  rw [terms9,next10]
  rfl
theorem value10 : a 10 = 280 := by
  change (terms 9).getLastD 0 = 280
  rw [terms10]
  rfl
theorem sums10 : ∀ m, SumReach set10 m ↔ InIntervals m intervals10 := by
  have h := interval_step set9 intervals9 sums9 280 (by decide +kernel)
  have he : unionFast intervals9 (shiftIntervals 280 intervals9) = intervals10 := by decide +kernel
  have hp : set10 = insert 280 set9 := by
    rw [set_eq10,set_eq9]
    change (prefix9 ++ [280]).toFinset = insert 280 prefix9.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix11 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516]
theorem nd11 : prefix11.Nodup :=
  List.Nodup.concat (show 516 ∉ prefix10 by decide +kernel) nd10
def set11 := listSet prefix11 nd11
theorem set_eq11 : set11 = prefix11.toFinset := listSet_eq prefix11 nd11
theorem sub11 : ∀ x ∈ prefix10, x ∈ prefix11 := by
  intro x hx
  change x ∈ prefix10 ++ [516]
  exact List.mem_append_left _ hx
def intervals11 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,751),(753,865),(867,1031),(1033,1075),(1077,1097),(1099,1102)]
theorem gaps11 : ∀ g ∈ ([4,26,70,236,350] : List ℕ), simpleGap prefix10 g := by
  intro g hg
  change g ∈ ([4,26,70,236] : List ℕ) ++ [350] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub10 g (gaps10 g hg)
  · have he : g = 350 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next11 : OMA.S_oeis_a126326.next prefix10 = 516 := by
  exact next_cert_set prefix10 set10 intervals10 [4,26,70,236,350] 516 set_eq10 sums10
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps11 (by decide +kernel)
theorem terms11 : terms 10 = prefix11 := by
  change terms 9 ++ [OMA.S_oeis_a126326.next (terms 9)] = prefix11
  rw [terms10,next11]
  rfl
theorem value11 : a 11 = 516 := by
  change (terms 10).getLastD 0 = 516
  rw [terms11]
  rfl
theorem sums11 : ∀ m, SumReach set11 m ↔ InIntervals m intervals11 := by
  have h := interval_step set10 intervals10 sums10 516 (by decide +kernel)
  have he : unionFast intervals10 (shiftIntervals 516 intervals10) = intervals11 := by decide +kernel
  have hp : set11 = insert 516 set10 := by
    rw [set_eq11,set_eq10]
    change (prefix10 ++ [516]).toFinset = insert 516 prefix10.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix12 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752]
theorem nd12 : prefix12.Nodup :=
  List.Nodup.concat (show 752 ∉ prefix11 by decide +kernel) nd11
def set12 := listSet prefix12 nd12
theorem set_eq12 : set12 = prefix12.toFinset := listSet_eq prefix12 nd12
theorem sub12 : ∀ x ∈ prefix11, x ∈ prefix12 := by
  intro x hx
  change x ∈ prefix11 ++ [752]
  exact List.mem_append_left _ hx
def intervals12 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,1617),(1619,1783),(1785,1827),(1829,1849),(1851,1854)]
theorem gaps12 : ∀ g ∈ ([4,26,70,236,350] : List ℕ), simpleGap prefix11 g := by
  exact fun g hg => simpleGap_mono _ _ sub11 g (gaps11 g hg)

theorem next12 : OMA.S_oeis_a126326.next prefix11 = 752 := by
  exact next_cert_set prefix11 set11 intervals11 [4,26,70,236,350] 752 set_eq11 sums11
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps12 (by decide +kernel)
theorem terms12 : terms 11 = prefix12 := by
  change terms 10 ++ [OMA.S_oeis_a126326.next (terms 10)] = prefix12
  rw [terms11,next12]
  rfl
theorem value12 : a 12 = 752 := by
  change (terms 11).getLastD 0 = 752
  rw [terms12]
  rfl
theorem sums12 : ∀ m, SumReach set12 m ↔ InIntervals m intervals12 := by
  have h := interval_step set11 intervals11 sums11 752 (by decide +kernel)
  have he : unionFast intervals11 (shiftIntervals 752 intervals11) = intervals12 := by decide +kernel
  have hp : set12 = insert 752 set11 := by
    rw [set_eq12,set_eq11]
    change (prefix11 ++ [752]).toFinset = insert 752 prefix11.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix13 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618]
theorem nd13 : prefix13.Nodup :=
  List.Nodup.concat (show 1618 ∉ prefix12 by decide +kernel) nd12
def set13 := listSet prefix13 nd13
theorem set_eq13 : set13 = prefix13.toFinset := listSet_eq prefix13 nd13
theorem sub13 : ∀ x ∈ prefix12, x ∈ prefix13 := by
  intro x hx
  change x ∈ prefix12 ++ [1618]
  exact List.mem_append_left _ hx
def intervals13 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,1967),(1969,3121),(3123,3235),(3237,3401),(3403,3445),(3447,3467),(3469,3472)]
theorem gaps13 : ∀ g ∈ ([4,26,70,236,350,1504] : List ℕ), simpleGap prefix12 g := by
  intro g hg
  change g ∈ ([4,26,70,236,350] : List ℕ) ++ [1504] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub12 g (gaps12 g hg)
  · have he : g = 1504 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next13 : OMA.S_oeis_a126326.next prefix12 = 1618 := by
  exact next_cert_set prefix12 set12 intervals12 [4,26,70,236,350,1504] 1618 set_eq12 sums12
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps13 (by decide +kernel)
theorem terms13 : terms 12 = prefix13 := by
  change terms 11 ++ [OMA.S_oeis_a126326.next (terms 11)] = prefix13
  rw [terms12,next13]
  rfl
theorem value13 : a 13 = 1618 := by
  change (terms 12).getLastD 0 = 1618
  rw [terms13]
  rfl
theorem sums13 : ∀ m, SumReach set13 m ↔ InIntervals m intervals13 := by
  have h := interval_step set12 intervals12 sums12 1618 (by decide +kernel)
  have he : unionFast intervals12 (shiftIntervals 1618 intervals12) = intervals13 := by decide +kernel
  have hp : set13 = insert 1618 set12 := by
    rw [set_eq13,set_eq12]
    change (prefix12 ++ [1618]).toFinset = insert 1618 prefix12.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix14 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968]
theorem nd14 : prefix14.Nodup :=
  List.Nodup.concat (show 1968 ∉ prefix13 by decide +kernel) nd13
def set14 := listSet prefix14 nd14
theorem set_eq14 : set14 = prefix14.toFinset := listSet_eq prefix14 nd14
theorem sub14 : ∀ x ∈ prefix13, x ∈ prefix14 := by
  intro x hx
  change x ∈ prefix13 ++ [1968]
  exact List.mem_append_left _ hx
def intervals14 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,5089),(5091,5203),(5205,5369),(5371,5413),(5415,5435),(5437,5440)]
theorem gaps14 : ∀ g ∈ ([4,26,70,236,350,1504] : List ℕ), simpleGap prefix13 g := by
  exact fun g hg => simpleGap_mono _ _ sub13 g (gaps13 g hg)

theorem next14 : OMA.S_oeis_a126326.next prefix13 = 1968 := by
  exact next_cert_set prefix13 set13 intervals13 [4,26,70,236,350,1504] 1968 set_eq13 sums13
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps14 (by decide +kernel)
theorem terms14 : terms 13 = prefix14 := by
  change terms 12 ++ [OMA.S_oeis_a126326.next (terms 12)] = prefix14
  rw [terms13,next14]
  rfl
theorem value14 : a 14 = 1968 := by
  change (terms 13).getLastD 0 = 1968
  rw [terms14]
  rfl
theorem sums14 : ∀ m, SumReach set14 m ↔ InIntervals m intervals14 := by
  have h := interval_step set13 intervals13 sums13 1968 (by decide +kernel)
  have he : unionFast intervals13 (shiftIntervals 1968 intervals13) = intervals14 := by decide +kernel
  have hp : set14 = insert 1968 set13 := by
    rw [set_eq14,set_eq13]
    change (prefix13 ++ [1968]).toFinset = insert 1968 prefix13.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix15 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090]
theorem nd15 : prefix15.Nodup :=
  List.Nodup.concat (show 5090 ∉ prefix14 by decide +kernel) nd14
def set15 := listSet prefix15 nd15
theorem set_eq15 : set15 = prefix15.toFinset := listSet_eq prefix15 nd15
theorem sub15 : ∀ x ∈ prefix14, x ∈ prefix15 := by
  intro x hx
  change x ∈ prefix14 ++ [5090]
  exact List.mem_append_left _ hx
def intervals15 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,6593),(6595,9025),(9027,10179),(10181,10293),(10295,10459),(10461,10503),(10505,10525),(10527,10530)]
theorem gaps15 : ∀ g ∈ ([4,26,70,236,350,1504,3936] : List ℕ), simpleGap prefix14 g := by
  intro g hg
  change g ∈ ([4,26,70,236,350,1504] : List ℕ) ++ [3936] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub14 g (gaps14 g hg)
  · have he : g = 3936 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next15 : OMA.S_oeis_a126326.next prefix14 = 5090 := by
  exact next_cert_set prefix14 set14 intervals14 [4,26,70,236,350,1504,3936] 5090 set_eq14 sums14
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps15 (by decide +kernel)
theorem terms15 : terms 14 = prefix15 := by
  change terms 13 ++ [OMA.S_oeis_a126326.next (terms 13)] = prefix15
  rw [terms14,next15]
  rfl
theorem value15 : a 15 = 5090 := by
  change (terms 14).getLastD 0 = 5090
  rw [terms15]
  rfl
theorem sums15 : ∀ m, SumReach set15 m ↔ InIntervals m intervals15 := by
  have h := interval_step set14 intervals14 sums14 5090 (by decide +kernel)
  have he : unionFast intervals14 (shiftIntervals 5090 intervals14) = intervals15 := by decide +kernel
  have hp : set15 = insert 5090 set14 := by
    rw [set_eq15,set_eq14]
    change (prefix14 ++ [5090]).toFinset = insert 5090 prefix14.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix16 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594]
theorem nd16 : prefix16.Nodup :=
  List.Nodup.concat (show 6594 ∉ prefix15 by decide +kernel) nd15
def set16 := listSet prefix16 nd16
theorem set_eq16 : set16 = prefix16.toFinset := listSet_eq prefix16 nd16
theorem sub16 : ∀ x ∈ prefix15, x ∈ prefix16 := by
  intro x hx
  change x ∈ prefix15 ++ [6594]
  exact List.mem_append_left _ hx
def intervals16 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,15619),(15621,16773),(16775,16887),(16889,17053),(17055,17097),(17099,17119),(17121,17124)]
theorem gaps16 : ∀ g ∈ ([4,26,70,236,350,1504,3936] : List ℕ), simpleGap prefix15 g := by
  exact fun g hg => simpleGap_mono _ _ sub15 g (gaps15 g hg)

theorem next16 : OMA.S_oeis_a126326.next prefix15 = 6594 := by
  exact next_cert_set prefix15 set15 intervals15 [4,26,70,236,350,1504,3936] 6594 set_eq15 sums15
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps16 (by decide +kernel)
theorem terms16 : terms 15 = prefix16 := by
  change terms 14 ++ [OMA.S_oeis_a126326.next (terms 14)] = prefix16
  rw [terms15,next16]
  rfl
theorem value16 : a 16 = 6594 := by
  change (terms 15).getLastD 0 = 6594
  rw [terms16]
  rfl
theorem sums16 : ∀ m, SumReach set16 m ↔ InIntervals m intervals16 := by
  have h := interval_step set15 intervals15 sums15 6594 (by decide +kernel)
  have he : unionFast intervals15 (shiftIntervals 6594 intervals15) = intervals16 := by decide +kernel
  have hp : set16 = insert 6594 set15 := by
    rw [set_eq16,set_eq15]
    change (prefix15 ++ [6594]).toFinset = insert 6594 prefix15.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix17 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620]
theorem nd17 : prefix17.Nodup :=
  List.Nodup.concat (show 15620 ∉ prefix16 by decide +kernel) nd16
def set17 := listSet prefix17 nd17
theorem set_eq17 : set17 = prefix17.toFinset := listSet_eq prefix17 nd17
theorem sub17 : ∀ x ∈ prefix16, x ∈ prefix17 := by
  intro x hx
  change x ∈ prefix16 ++ [15620]
  exact List.mem_append_left _ hx
def intervals17 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,19555),(19557,28807),(28809,31239),(31241,32393),(32395,32507),(32509,32673),(32675,32717),(32719,32739),(32741,32744)]
theorem gaps17 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188] : List ℕ), simpleGap prefix16 g := by
  intro g hg
  change g ∈ ([4,26,70,236,350,1504,3936] : List ℕ) ++ [13188] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub16 g (gaps16 g hg)
  · have he : g = 13188 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next17 : OMA.S_oeis_a126326.next prefix16 = 15620 := by
  exact next_cert_set prefix16 set16 intervals16 [4,26,70,236,350,1504,3936,13188] 15620 set_eq16 sums16
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps17 (by decide +kernel)
theorem terms17 : terms 16 = prefix17 := by
  change terms 15 ++ [OMA.S_oeis_a126326.next (terms 15)] = prefix17
  rw [terms16,next17]
  rfl
theorem value17 : a 17 = 15620 := by
  change (terms 16).getLastD 0 = 15620
  rw [terms17]
  rfl
theorem sums17 : ∀ m, SumReach set17 m ↔ InIntervals m intervals17 := by
  have h := interval_step set16 intervals16 sums16 15620 (by decide +kernel)
  have he : unionFast intervals16 (shiftIntervals 15620 intervals16) = intervals17 := by decide +kernel
  have hp : set17 = insert 15620 set16 := by
    rw [set_eq17,set_eq16]
    change (prefix16 ++ [15620]).toFinset = insert 15620 prefix16.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix18 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556]
theorem nd18 : prefix18.Nodup :=
  List.Nodup.concat (show 19556 ∉ prefix17 by decide +kernel) nd17
def set18 := listSet prefix18 nd18
theorem set_eq18 : set18 = prefix18.toFinset := listSet_eq prefix18 nd18
theorem sub18 : ∀ x ∈ prefix17, x ∈ prefix18 := by
  intro x hx
  change x ∈ prefix17 ++ [19556]
  exact List.mem_append_left _ hx
def intervals18 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,48363),(48365,50795),(50797,51949),(51951,52063),(52065,52229),(52231,52273),(52275,52295),(52297,52300)]
theorem gaps18 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188] : List ℕ), simpleGap prefix17 g := by
  exact fun g hg => simpleGap_mono _ _ sub17 g (gaps17 g hg)

theorem next18 : OMA.S_oeis_a126326.next prefix17 = 19556 := by
  exact next_cert_set prefix17 set17 intervals17 [4,26,70,236,350,1504,3936,13188] 19556 set_eq17 sums17
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps18 (by decide +kernel)
theorem terms18 : terms 17 = prefix18 := by
  change terms 16 ++ [OMA.S_oeis_a126326.next (terms 16)] = prefix18
  rw [terms17,next18]
  rfl
theorem value18 : a 18 = 19556 := by
  change (terms 17).getLastD 0 = 19556
  rw [terms18]
  rfl
theorem sums18 : ∀ m, SumReach set18 m ↔ InIntervals m intervals18 := by
  have h := interval_step set17 intervals17 sums17 19556 (by decide +kernel)
  have he : unionFast intervals17 (shiftIntervals 19556 intervals17) = intervals18 := by decide +kernel
  have hp : set18 = insert 19556 set17 := by
    rw [set_eq18,set_eq17]
    change (prefix17 ++ [19556]).toFinset = insert 19556 prefix17.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix19 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364]
theorem nd19 : prefix19.Nodup :=
  List.Nodup.concat (show 48364 ∉ prefix18 by decide +kernel) nd18
def set19 := listSet prefix19 nd19
theorem set_eq19 : set19 = prefix19.toFinset := listSet_eq prefix19 nd19
theorem sub19 : ∀ x ∈ prefix18, x ∈ prefix19 := by
  intro x hx
  change x ∈ prefix18 ++ [48364]
  exact List.mem_append_left _ hx
def intervals19 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,61551),(61553,87475),(87477,96727),(96729,99159),(99161,100313),(100315,100427),(100429,100593),(100595,100637),(100639,100659),(100661,100664)]
theorem gaps19 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112] : List ℕ), simpleGap prefix18 g := by
  intro g hg
  change g ∈ ([4,26,70,236,350,1504,3936,13188] : List ℕ) ++ [39112] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub18 g (gaps18 g hg)
  · have he : g = 39112 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next19 : OMA.S_oeis_a126326.next prefix18 = 48364 := by
  exact next_cert_set prefix18 set18 intervals18 [4,26,70,236,350,1504,3936,13188,39112] 48364 set_eq18 sums18
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps19 (by decide +kernel)
theorem terms19 : terms 18 = prefix19 := by
  change terms 17 ++ [OMA.S_oeis_a126326.next (terms 17)] = prefix19
  rw [terms18,next19]
  rfl
theorem value19 : a 19 = 48364 := by
  change (terms 18).getLastD 0 = 48364
  rw [terms19]
  rfl
theorem sums19 : ∀ m, SumReach set19 m ↔ InIntervals m intervals19 := by
  have h := interval_step set18 intervals18 sums18 48364 (by decide +kernel)
  have he : unionFast intervals18 (shiftIntervals 48364 intervals18) = intervals19 := by decide +kernel
  have hp : set19 = insert 48364 set18 := by
    rw [set_eq19,set_eq18]
    change (prefix18 ++ [48364]).toFinset = insert 48364 prefix18.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix20 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552]
theorem nd20 : prefix20.Nodup :=
  List.Nodup.concat (show 61552 ∉ prefix19 by decide +kernel) nd19
def set20 := listSet prefix20 nd20
theorem set_eq20 : set20 = prefix20.toFinset := listSet_eq prefix20 nd20
theorem sub20 : ∀ x ∈ prefix19, x ∈ prefix20 := by
  intro x hx
  change x ∈ prefix19 ++ [61552]
  exact List.mem_append_left _ hx
def intervals20 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,149027),(149029,158279),(158281,160711),(160713,161865),(161867,161979),(161981,162145),(162147,162189),(162191,162211),(162213,162216)]
theorem gaps20 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112] : List ℕ), simpleGap prefix19 g := by
  exact fun g hg => simpleGap_mono _ _ sub19 g (gaps19 g hg)

theorem next20 : OMA.S_oeis_a126326.next prefix19 = 61552 := by
  exact next_cert_set prefix19 set19 intervals19 [4,26,70,236,350,1504,3936,13188,39112] 61552 set_eq19 sums19
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps20 (by decide +kernel)
theorem terms20 : terms 19 = prefix20 := by
  change terms 18 ++ [OMA.S_oeis_a126326.next (terms 18)] = prefix20
  rw [terms19,next20]
  rfl
theorem value20 : a 20 = 61552 := by
  change (terms 19).getLastD 0 = 61552
  rw [terms20]
  rfl
theorem sums20 : ∀ m, SumReach set20 m ↔ InIntervals m intervals20 := by
  have h := interval_step set19 intervals19 sums19 61552 (by decide +kernel)
  have he : unionFast intervals19 (shiftIntervals 61552 intervals19) = intervals20 := by decide +kernel
  have hp : set20 = insert 61552 set19 := by
    rw [set_eq20,set_eq19]
    change (prefix19 ++ [61552]).toFinset = insert 61552 prefix19.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix21 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028]
theorem nd21 : prefix21.Nodup :=
  List.Nodup.concat (show 149028 ∉ prefix20 by decide +kernel) nd20
def set21 := listSet prefix21 nd21
theorem set_eq21 : set21 = prefix21.toFinset := listSet_eq prefix21 nd21
theorem sub21 : ∀ x ∈ prefix20, x ∈ prefix21 := by
  intro x hx
  change x ∈ prefix20 ++ [149028]
  exact List.mem_append_left _ hx
def intervals21 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,188139),(188141,272131),(272133,298055),(298057,307307),(307309,309739),(309741,310893),(310895,311007),(311009,311173),(311175,311217),(311219,311239),(311241,311244)]
theorem gaps21 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104] : List ℕ), simpleGap prefix20 g := by
  intro g hg
  change g ∈ ([4,26,70,236,350,1504,3936,13188,39112] : List ℕ) ++ [123104] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub20 g (gaps20 g hg)
  · have he : g = 123104 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next21 : OMA.S_oeis_a126326.next prefix20 = 149028 := by
  exact next_cert_set prefix20 set20 intervals20 [4,26,70,236,350,1504,3936,13188,39112,123104] 149028 set_eq20 sums20
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps21 (by decide +kernel)
theorem terms21 : terms 20 = prefix21 := by
  change terms 19 ++ [OMA.S_oeis_a126326.next (terms 19)] = prefix21
  rw [terms20,next21]
  rfl
theorem value21 : a 21 = 149028 := by
  change (terms 20).getLastD 0 = 149028
  rw [terms21]
  rfl
theorem sums21 : ∀ m, SumReach set21 m ↔ InIntervals m intervals21 := by
  have h := interval_step set20 intervals20 sums20 149028 (by decide +kernel)
  have he : unionFast intervals20 (shiftIntervals 149028 intervals20) = intervals21 := by decide +kernel
  have hp : set21 = insert 149028 set20 := by
    rw [set_eq21,set_eq20]
    change (prefix20 ++ [149028]).toFinset = insert 149028 prefix20.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix22 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028,188140]
theorem nd22 : prefix22.Nodup :=
  List.Nodup.concat (show 188140 ∉ prefix21 by decide +kernel) nd21
def set22 := listSet prefix22 nd22
theorem set_eq22 : set22 = prefix22.toFinset := listSet_eq prefix22 nd22
theorem sub22 : ∀ x ∈ prefix21, x ∈ prefix22 := by
  intro x hx
  change x ∈ prefix21 ++ [188140]
  exact List.mem_append_left _ hx
def intervals22 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,376279),(376281,460271),(460273,486195),(486197,495447),(495449,497879),(497881,499033),(499035,499147),(499149,499313),(499315,499357),(499359,499379),(499381,499384)]
theorem gaps22 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104] : List ℕ), simpleGap prefix21 g := by
  exact fun g hg => simpleGap_mono _ _ sub21 g (gaps21 g hg)

theorem next22 : OMA.S_oeis_a126326.next prefix21 = 188140 := by
  exact next_cert_set prefix21 set21 intervals21 [4,26,70,236,350,1504,3936,13188,39112,123104] 188140 set_eq21 sums21
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps22 (by decide +kernel)
theorem terms22 : terms 21 = prefix22 := by
  change terms 20 ++ [OMA.S_oeis_a126326.next (terms 20)] = prefix22
  rw [terms21,next22]
  rfl
theorem value22 : a 22 = 188140 := by
  change (terms 21).getLastD 0 = 188140
  rw [terms22]
  rfl
theorem sums22 : ∀ m, SumReach set22 m ↔ InIntervals m intervals22 := by
  have h := interval_step set21 intervals21 sums21 188140 (by decide +kernel)
  have he : unionFast intervals21 (shiftIntervals 188140 intervals21) = intervals22 := by decide +kernel
  have hp : set22 = insert 188140 set21 := by
    rw [set_eq22,set_eq21]
    change (prefix21 ++ [188140]).toFinset = insert 188140 prefix21.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix23 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028,188140,460272]
theorem nd23 : prefix23.Nodup :=
  List.Nodup.concat (show 460272 ∉ prefix22 by decide +kernel) nd22
def set23 := listSet prefix23 nd23
theorem set_eq23 : set23 = prefix23.toFinset := listSet_eq prefix23 nd23
theorem sub23 : ∀ x ∈ prefix22, x ∈ prefix23 := by
  intro x hx
  change x ∈ prefix22 ++ [460272]
  exact List.mem_append_left _ hx
def intervals23 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,376279),(376281,583375),(583377,836551),(836553,920543),(920545,946467),(946469,955719),(955721,958151),(958153,959305),(959307,959419),(959421,959585),(959587,959629),(959631,959651),(959653,959656)]
theorem gaps23 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280] : List ℕ), simpleGap prefix22 g := by
  intro g hg
  change g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104] : List ℕ) ++ [376280] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub22 g (gaps22 g hg)
  · have he : g = 376280 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next23 : OMA.S_oeis_a126326.next prefix22 = 460272 := by
  exact next_cert_set prefix22 set22 intervals22 [4,26,70,236,350,1504,3936,13188,39112,123104,376280] 460272 set_eq22 sums22
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps23 (by decide +kernel)
theorem terms23 : terms 22 = prefix23 := by
  change terms 21 ++ [OMA.S_oeis_a126326.next (terms 21)] = prefix23
  rw [terms22,next23]
  rfl
theorem value23 : a 23 = 460272 := by
  change (terms 22).getLastD 0 = 460272
  rw [terms23]
  rfl
theorem sums23 : ∀ m, SumReach set23 m ↔ InIntervals m intervals23 := by
  have h := interval_step set22 intervals22 sums22 460272 (by decide +kernel)
  have he : unionFast intervals22 (shiftIntervals 460272 intervals22) = intervals23 := by decide +kernel
  have hp : set23 = insert 460272 set22 := by
    rw [set_eq23,set_eq22]
    change (prefix22 ++ [460272]).toFinset = insert 460272 prefix22.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix24 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028,188140,460272,583376]
theorem nd24 : prefix24.Nodup :=
  List.Nodup.concat (show 583376 ∉ prefix23 by decide +kernel) nd23
def set24 := listSet prefix24 nd24
theorem set_eq24 : set24 = prefix24.toFinset := listSet_eq prefix24 nd24
theorem sub24 : ∀ x ∈ prefix23, x ∈ prefix24 := by
  intro x hx
  change x ∈ prefix23 ++ [583376]
  exact List.mem_append_left _ hx
def intervals24 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,376279),(376281,1166751),(1166753,1419927),(1419929,1503919),(1503921,1529843),(1529845,1539095),(1539097,1541527),(1541529,1542681),(1542683,1542795),(1542797,1542961),(1542963,1543005),(1543007,1543027),(1543029,1543032)]
theorem gaps24 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280] : List ℕ), simpleGap prefix23 g := by
  exact fun g hg => simpleGap_mono _ _ sub23 g (gaps23 g hg)

theorem next24 : OMA.S_oeis_a126326.next prefix23 = 583376 := by
  exact next_cert_set prefix23 set23 intervals23 [4,26,70,236,350,1504,3936,13188,39112,123104,376280] 583376 set_eq23 sums23
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps24 (by decide +kernel)
theorem terms24 : terms 23 = prefix24 := by
  change terms 22 ++ [OMA.S_oeis_a126326.next (terms 22)] = prefix24
  rw [terms23,next24]
  rfl
theorem value24 : a 24 = 583376 := by
  change (terms 23).getLastD 0 = 583376
  rw [terms24]
  rfl
theorem sums24 : ∀ m, SumReach set24 m ↔ InIntervals m intervals24 := by
  have h := interval_step set23 intervals23 sums23 583376 (by decide +kernel)
  have he : unionFast intervals23 (shiftIntervals 583376 intervals23) = intervals24 := by decide +kernel
  have hp : set24 = insert 583376 set23 := by
    rw [set_eq24,set_eq23]
    change (prefix23 ++ [583376]).toFinset = insert 583376 prefix23.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix25 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028,188140,460272,583376,1419928]
theorem nd25 : prefix25.Nodup :=
  List.Nodup.concat (show 1419928 ∉ prefix24 by decide +kernel) nd24
def set25 := listSet prefix25 nd25
theorem set_eq25 : set25 = prefix25.toFinset := listSet_eq prefix25 nd25
theorem sub25 : ∀ x ∈ prefix24, x ∈ prefix25 := by
  intro x hx
  change x ∈ prefix24 ++ [1419928]
  exact List.mem_append_left _ hx
def intervals25 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,376279),(376281,1166751),(1166753,1796207),(1796209,2586679),(2586681,2839855),(2839857,2923847),(2923849,2949771),(2949773,2959023),(2959025,2961455),(2961457,2962609),(2962611,2962723),(2962725,2962889),(2962891,2962933),(2962935,2962955),(2962957,2962960)]
theorem gaps25 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752] : List ℕ), simpleGap prefix24 g := by
  intro g hg
  change g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280] : List ℕ) ++ [1166752] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub24 g (gaps24 g hg)
  · have he : g = 1166752 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next25 : OMA.S_oeis_a126326.next prefix24 = 1419928 := by
  exact next_cert_set prefix24 set24 intervals24 [4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752] 1419928 set_eq24 sums24
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps25 (by decide +kernel)
theorem terms25 : terms 24 = prefix25 := by
  change terms 23 ++ [OMA.S_oeis_a126326.next (terms 23)] = prefix25
  rw [terms24,next25]
  rfl
theorem value25 : a 25 = 1419928 := by
  change (terms 24).getLastD 0 = 1419928
  rw [terms25]
  rfl
theorem sums25 : ∀ m, SumReach set25 m ↔ InIntervals m intervals25 := by
  have h := interval_step set24 intervals24 sums24 1419928 (by decide +kernel)
  have he : unionFast intervals24 (shiftIntervals 1419928 intervals24) = intervals25 := by decide +kernel
  have hp : set25 = insert 1419928 set24 := by
    rw [set_eq25,set_eq24]
    change (prefix24 ++ [1419928]).toFinset = insert 1419928 prefix24.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix26 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028,188140,460272,583376,1419928,1796208]
theorem nd26 : prefix26.Nodup :=
  List.Nodup.concat (show 1796208 ∉ prefix25 by decide +kernel) nd25
def set26 := listSet prefix26 nd26
theorem set_eq26 : set26 = prefix26.toFinset := listSet_eq prefix26 nd26
theorem sub26 : ∀ x ∈ prefix25, x ∈ prefix26 := by
  intro x hx
  change x ∈ prefix25 ++ [1796208]
  exact List.mem_append_left _ hx
def intervals26 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,376279),(376281,1166751),(1166753,3592415),(3592417,4382887),(4382889,4636063),(4636065,4720055),(4720057,4745979),(4745981,4755231),(4755233,4757663),(4757665,4758817),(4758819,4758931),(4758933,4759097),(4759099,4759141),(4759143,4759163),(4759165,4759168)]
theorem gaps26 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752] : List ℕ), simpleGap prefix25 g := by
  exact fun g hg => simpleGap_mono _ _ sub25 g (gaps25 g hg)

theorem next26 : OMA.S_oeis_a126326.next prefix25 = 1796208 := by
  exact next_cert_set prefix25 set25 intervals25 [4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752] 1796208 set_eq25 sums25
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps26 (by decide +kernel)
theorem terms26 : terms 25 = prefix26 := by
  change terms 24 ++ [OMA.S_oeis_a126326.next (terms 24)] = prefix26
  rw [terms25,next26]
  rfl
theorem value26 : a 26 = 1796208 := by
  change (terms 25).getLastD 0 = 1796208
  rw [terms26]
  rfl
theorem sums26 : ∀ m, SumReach set26 m ↔ InIntervals m intervals26 := by
  have h := interval_step set25 intervals25 sums25 1796208 (by decide +kernel)
  have he : unionFast intervals25 (shiftIntervals 1796208 intervals25) = intervals26 := by decide +kernel
  have hp : set26 = insert 1796208 set25 := by
    rw [set_eq26,set_eq25]
    change (prefix25 ++ [1796208]).toFinset = insert 1796208 prefix25.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix27 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028,188140,460272,583376,1419928,1796208,4382888]
theorem nd27 : prefix27.Nodup :=
  List.Nodup.concat (show 4382888 ∉ prefix26 by decide +kernel) nd26
def set27 := listSet prefix27 nd27
theorem set_eq27 : set27 = prefix27.toFinset := listSet_eq prefix27 nd27
theorem sub27 : ∀ x ∈ prefix26, x ∈ prefix27 := by
  intro x hx
  change x ∈ prefix26 ++ [4382888]
  exact List.mem_append_left _ hx
def intervals27 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,376279),(376281,1166751),(1166753,3592415),(3592417,5549639),(5549641,7975303),(7975305,8765775),(8765777,9018951),(9018953,9102943),(9102945,9128867),(9128869,9138119),(9138121,9140551),(9140553,9141705),(9141707,9141819),(9141821,9141985),(9141987,9142029),(9142031,9142051),(9142053,9142056)]
theorem gaps27 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752,3592416] : List ℕ), simpleGap prefix26 g := by
  intro g hg
  change g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752] : List ℕ) ++ [3592416] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub26 g (gaps26 g hg)
  · have he : g = 3592416 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next27 : OMA.S_oeis_a126326.next prefix26 = 4382888 := by
  exact next_cert_set prefix26 set26 intervals26 [4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752,3592416] 4382888 set_eq26 sums26
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps27 (by decide +kernel)
theorem terms27 : terms 26 = prefix27 := by
  change terms 25 ++ [OMA.S_oeis_a126326.next (terms 25)] = prefix27
  rw [terms26,next27]
  rfl
theorem value27 : a 27 = 4382888 := by
  change (terms 26).getLastD 0 = 4382888
  rw [terms27]
  rfl
theorem sums27 : ∀ m, SumReach set27 m ↔ InIntervals m intervals27 := by
  have h := interval_step set26 intervals26 sums26 4382888 (by decide +kernel)
  have he : unionFast intervals26 (shiftIntervals 4382888 intervals26) = intervals27 := by decide +kernel
  have hp : set27 = insert 4382888 set26 := by
    rw [set_eq27,set_eq26]
    change (prefix26 ++ [4382888]).toFinset = insert 4382888 prefix26.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix28 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028,188140,460272,583376,1419928,1796208,4382888,5549640]
theorem nd28 : prefix28.Nodup :=
  List.Nodup.concat (show 5549640 ∉ prefix27 by decide +kernel) nd27
def set28 := listSet prefix28 nd28
theorem set_eq28 : set28 = prefix28.toFinset := listSet_eq prefix28 nd28
theorem sub28 : ∀ x ∈ prefix27, x ∈ prefix28 := by
  intro x hx
  change x ∈ prefix27 ++ [5549640]
  exact List.mem_append_left _ hx
def intervals28 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,376279),(376281,1166751),(1166753,3592415),(3592417,11099279),(11099281,13524943),(13524945,14315415),(14315417,14568591),(14568593,14652583),(14652585,14678507),(14678509,14687759),(14687761,14690191),(14690193,14691345),(14691347,14691459),(14691461,14691625),(14691627,14691669),(14691671,14691691),(14691693,14691696)]
theorem gaps28 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752,3592416] : List ℕ), simpleGap prefix27 g := by
  exact fun g hg => simpleGap_mono _ _ sub27 g (gaps27 g hg)

theorem next28 : OMA.S_oeis_a126326.next prefix27 = 5549640 := by
  exact next_cert_set prefix27 set27 intervals27 [4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752,3592416] 5549640 set_eq27 sums27
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps28 (by decide +kernel)
theorem terms28 : terms 27 = prefix28 := by
  change terms 26 ++ [OMA.S_oeis_a126326.next (terms 26)] = prefix28
  rw [terms27,next28]
  rfl
theorem value28 : a 28 = 5549640 := by
  change (terms 27).getLastD 0 = 5549640
  rw [terms28]
  rfl
theorem sums28 : ∀ m, SumReach set28 m ↔ InIntervals m intervals28 := by
  have h := interval_step set27 intervals27 sums27 5549640 (by decide +kernel)
  have he : unionFast intervals27 (shiftIntervals 5549640 intervals27) = intervals28 := by decide +kernel
  have hp : set28 = insert 5549640 set27 := by
    rw [set_eq28,set_eq27]
    change (prefix27 ++ [5549640]).toFinset = insert 5549640 prefix27.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix29 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028,188140,460272,583376,1419928,1796208,4382888,5549640,13524944]
theorem nd29 : prefix29.Nodup :=
  List.Nodup.concat (show 13524944 ∉ prefix28 by decide +kernel) nd28
def set29 := listSet prefix29 nd29
theorem set_eq29 : set29 = prefix29.toFinset := listSet_eq prefix29 nd29
theorem sub29 : ∀ x ∈ prefix28, x ∈ prefix29 := by
  intro x hx
  change x ∈ prefix28 ++ [13524944]
  exact List.mem_append_left _ hx
def intervals29 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,376279),(376281,1166751),(1166753,3592415),(3592417,11099279),(11099281,17117359),(17117361,24624223),(24624225,27049887),(27049889,27840359),(27840361,28093535),(28093537,28177527),(28177529,28203451),(28203453,28212703),(28212705,28215135),(28215137,28216289),(28216291,28216403),(28216405,28216569),(28216571,28216613),(28216615,28216635),(28216637,28216640)]
theorem gaps29 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752,3592416,11099280] : List ℕ), simpleGap prefix28 g := by
  intro g hg
  change g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752,3592416] : List ℕ) ++ [11099280] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact simpleGap_mono _ _ sub28 g (gaps28 g hg)
  · have he : g = 11099280 := by simpa only [List.mem_singleton] using hg
    subst g
    decide +kernel

theorem next29 : OMA.S_oeis_a126326.next prefix28 = 13524944 := by
  exact next_cert_set prefix28 set28 intervals28 [4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752,3592416,11099280] 13524944 set_eq28 sums28
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps29 (by decide +kernel)
theorem terms29 : terms 28 = prefix29 := by
  change terms 27 ++ [OMA.S_oeis_a126326.next (terms 27)] = prefix29
  rw [terms28,next29]
  rfl
theorem value29 : a 29 = 13524944 := by
  change (terms 28).getLastD 0 = 13524944
  rw [terms29]
  rfl
theorem sums29 : ∀ m, SumReach set29 m ↔ InIntervals m intervals29 := by
  have h := interval_step set28 intervals28 sums28 13524944 (by decide +kernel)
  have he : unionFast intervals28 (shiftIntervals 13524944 intervals28) = intervals29 := by decide +kernel
  have hp : set29 = insert 13524944 set28 := by
    rw [set_eq29,set_eq28]
    change (prefix28 ++ [13524944]).toFinset = insert 13524944 prefix28.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

def prefix30 : List ℕ := [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594,15620,19556,48364,61552,149028,188140,460272,583376,1419928,1796208,4382888,5549640,13524944,17117360]
theorem nd30 : prefix30.Nodup :=
  List.Nodup.concat (show 17117360 ∉ prefix29 by decide +kernel) nd29
def set30 := listSet prefix30 nd30
theorem set_eq30 : set30 = prefix30.toFinset := listSet_eq prefix30 nd30
theorem sub30 : ∀ x ∈ prefix29, x ∈ prefix30 := by
  intro x hx
  change x ∈ prefix29 ++ [17117360]
  exact List.mem_append_left _ hx
def intervals30 : List (ℕ × ℕ) := [(0,3),(5,25),(27,69),(71,235),(237,349),(351,1503),(1505,3935),(3937,13187),(13189,39111),(39113,123103),(123105,376279),(376281,1166751),(1166753,3592415),(3592417,11099279),(11099281,34234719),(34234721,41741583),(41741585,44167247),(44167249,44957719),(44957721,45210895),(45210897,45294887),(45294889,45320811),(45320813,45330063),(45330065,45332495),(45332497,45333649),(45333651,45333763),(45333765,45333929),(45333931,45333973),(45333975,45333995),(45333997,45334000)]
theorem gaps30 : ∀ g ∈ ([4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752,3592416,11099280] : List ℕ), simpleGap prefix29 g := by
  exact fun g hg => simpleGap_mono _ _ sub29 g (gaps29 g hg)

theorem next30 : OMA.S_oeis_a126326.next prefix29 = 17117360 := by
  exact next_cert_set prefix29 set29 intervals29 [4,26,70,236,350,1504,3936,13188,39112,123104,376280,1166752,3592416,11099280] 17117360 set_eq29 sums29
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gaps30 (by decide +kernel)
theorem terms30 : terms 29 = prefix30 := by
  change terms 28 ++ [OMA.S_oeis_a126326.next (terms 28)] = prefix30
  rw [terms29,next30]
  rfl
theorem value30 : a 30 = 17117360 := by
  change (terms 29).getLastD 0 = 17117360
  rw [terms30]
  rfl
theorem sums30 : ∀ m, SumReach set30 m ↔ InIntervals m intervals30 := by
  have h := interval_step set29 intervals29 sums29 17117360 (by decide +kernel)
  have he : unionFast intervals29 (shiftIntervals 17117360 intervals29) = intervals30 := by decide +kernel
  have hp : set30 = insert 17117360 set29 := by
    rw [set_eq30,set_eq29]
    change (prefix29 ++ [17117360]).toFinset = insert 17117360 prefix29.toFinset
    simp [Finset.union_singleton]
  rw [he,← hp] at h
  exact h

theorem finite_recurrence (n : ℕ) (hn : 17 ≤ n) (hnmax : n ≤ 30) : (a n : ℤ) = 2*a (n-2)+4*a (n-4)-2*a (n-6) := by
  interval_cases n
  · norm_num [value17,value15,value13,value11]
  · norm_num [value18,value16,value14,value12]
  · norm_num [value19,value17,value15,value13]
  · norm_num [value20,value18,value16,value14]
  · norm_num [value21,value19,value17,value15]
  · norm_num [value22,value20,value18,value16]
  · norm_num [value23,value21,value19,value17]
  · norm_num [value24,value22,value20,value18]
  · norm_num [value25,value23,value21,value19]
  · norm_num [value26,value24,value22,value20]
  · norm_num [value27,value25,value23,value21]
  · norm_num [value28,value26,value24,value22]
  · norm_num [value29,value27,value25,value23]
  · norm_num [value30,value28,value26,value24]
end A126326Certificate
#print axioms A126326Certificate.finite_recurrence
