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
