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

end A126326Certificate
