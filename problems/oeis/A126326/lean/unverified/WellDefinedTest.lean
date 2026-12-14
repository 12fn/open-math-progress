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
namespace A126326WellDefined
open OMA.S_oeis_a126326

theorem covered_of_mem (L : List ℕ) (x : ℕ) (hx : x ∈ L) : Covered L x := by
  left
  refine ⟨{x},?_,by simp,Or.inl (by simp)⟩
  simpa using hx

theorem covered_mono (L M : List ℕ) (hLM : ∀ x ∈ L, x ∈ M) (n : ℕ)
    (h : Covered L n) : Covered M n := by
  rcases h with ⟨S,hS,hn,he⟩ | ⟨x,hx,k,hk,he⟩
  · refine Or.inl ⟨S,?_,hn,he⟩
    intro x hx
    exact List.mem_toFinset.mpr (hLM x (List.mem_toFinset.mp (hS hx)))
  · exact Or.inr ⟨x,hLM x hx,k,hk,he⟩

theorem exists_uncovered (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    ∃ n : ℕ, 0 < n ∧ ¬ Covered L n := by
  obtain ⟨p,hpbound,hp⟩ := Nat.exists_infinite_primes ((∑ x ∈ L.toFinset, x)+1)
  have hlt : ∀ x ∈ L, x < p := by
    intro x hx
    have h := Finset.single_le_sum (fun y _ => Nat.zero_le y) (List.mem_toFinset.mpr hx)
    omega
  refine ⟨p,hp.pos,?_⟩
  rintro (⟨S,hS,hne,he | he⟩ | ⟨x,hx,k,hk,he⟩)
  · have hle : (∑ x ∈ S, x) ≤ ∑ x ∈ L.toFinset, x :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (by intros; omega)
    omega
  · have hd : p ∣ ∏ x ∈ S, x := by rw [he]
    obtain ⟨x,hx,hd⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have hm := List.mem_toFinset.mp (hS hx)
    have := Nat.le_of_dvd (hpos x hm) hd
    have := hlt x hm
    omega
  · have hd : p ∣ x^k := by rw [he]
    have hd' := hp.dvd_of_dvd_pow hd
    have := Nat.le_of_dvd (hpos x hx) hd'
    have := hlt x hx
    omega

theorem next_spec (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    0 < OMA.S_oeis_a126326.next L ∧ ¬Covered L (OMA.S_oeis_a126326.next L) :=
  Nat.sInf_mem (exists_uncovered L hpos)

theorem below_next (L : List ℕ) (m : ℕ) (hm : 0 < m)
    (hml : m < OMA.S_oeis_a126326.next L) : Covered L m := by
  by_contra h
  have : OMA.S_oeis_a126326.next L ≤ m := Nat.sInf_le ⟨hm,h⟩
  omega

theorem next_lt_next_append (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    OMA.S_oeis_a126326.next L < OMA.S_oeis_a126326.next (L++[OMA.S_oeis_a126326.next L]) := by
  have hnewpos : ∀ x ∈ L++[OMA.S_oeis_a126326.next L], 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hpos x hx
    · have he : x = OMA.S_oeis_a126326.next L := by simpa using hx
      rw [he]
      exact (next_spec L hpos).1
  have hy := next_spec (L++[OMA.S_oeis_a126326.next L]) hnewpos
  by_contra hle
  have hle' : OMA.S_oeis_a126326.next (L++[OMA.S_oeis_a126326.next L]) ≤ OMA.S_oeis_a126326.next L := by omega
  rcases lt_or_eq_of_le hle' with hlt | he
  · apply hy.2
    exact covered_mono L _ (fun x hx => List.mem_append_left _ hx) _ (below_next L _ hy.1 hlt)
  · apply hy.2
    rw [he]
    exact covered_of_mem _ _ (by simp)

theorem terms_positive (n : ℕ) : ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    intro x hx
    rw [terms] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · have he : x = OMA.S_oeis_a126326.next (terms n) := by simpa using hx
      rw [he]
      exact (next_spec (terms n) ih).1

theorem terms_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms]
    have hn : OMA.S_oeis_a126326.next (terms n) ∉ terms n := by
      intro h
      exact (next_spec (terms n) (terms_positive n)).2 (covered_of_mem _ _ h)
    simpa only [List.concat_eq_append] using List.Nodup.concat hn ih

theorem next_terms_strict (n : ℕ) :
    OMA.S_oeis_a126326.next (terms n) < OMA.S_oeis_a126326.next (terms (n+1)) := by
  rw [terms]
  exact next_lt_next_append _ (terms_positive n)

theorem a_next (n : ℕ) : a (n+2) = OMA.S_oeis_a126326.next (terms n) := by
  simp [a,terms]

theorem a_strictMono : StrictMono (fun n : ℕ => a (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    change 1 < a 2
    rw [a_next]
    have hs := next_spec (terms 0) (terms_positive 0)
    have hn : OMA.S_oeis_a126326.next (terms 0) ≠ 1 := by
      intro he
      apply hs.2
      rw [he]
      exact covered_of_mem _ _ (by simp [terms])
    omega
  | succ n =>
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, a_next] using next_terms_strict n

end A126326WellDefined

#print axioms A126326WellDefined.a_strictMono
