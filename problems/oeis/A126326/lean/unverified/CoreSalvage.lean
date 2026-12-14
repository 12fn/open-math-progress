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

namespace A126326Squares

abbrev State (R : Type*) := R × R × R

def step {R : Type*} [Ring R] (v : State R) : State R :=
  (v.2.1, v.2.2, 219*v.2.2 - 651*v.2.1 + v.1)

def castState (p : ℕ) (v : State ℤ) : State (ZMod p) := (v.1, v.2.1, v.2.2)

theorem cast_step (p : ℕ) : Function.Semiconj (castState p) step step := by
  intro v
  simp [castState, step]

def value (v : State ℤ) (k : ℕ) : ℤ := (step^[k] v).1

def squareResidue (p : ℕ) (z : ZMod p) : Prop :=
  ∃ x ∈ Finset.range p, (x*x) % p = z.val

instance (p : ℕ) (z : ZMod p) : Decidable (squareResidue p z) := by
  unfold squareResidue
  infer_instance

theorem squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
    squareResidue p z := by
  rcases hz with ⟨y,rfl⟩
  exact ⟨y.val,Finset.mem_range.mpr (ZMod.val_lt y),(ZMod.val_mul y y).symm⟩

theorem square_constraint (p t : ℕ) [NeZero p] (v : State ℤ)
    (hperiod : step^[t] (castState p v) = castState p v)
    (k : ℕ) (hs : IsSquare (value v k)) :
    squareResidue p ((step^[k % t] (castState p v)).1) := by
  have hp : Function.IsPeriodicPt step t (castState p v) := hperiod
  rw [hp.iterate_mod_apply k]
  have hc := (cast_step p).iterate_right k v
  have he := congrArg (fun z : State (ZMod p) => z.1) hc
  change (value v k : ZMod p) = (step^[k] (castState p v)).1 at he
  rw [← he]
  apply squareResidue_of_square
  rcases hs with ⟨u,hu⟩
  refine ⟨(u : ZMod p), ?_⟩
  simpa only [Int.cast_mul] using congrArg (fun x : ℤ => (x : ZMod p)) hu


def lifts (old factor : ℕ) (A : List ℕ) : List ℕ :=
  (List.range factor).flatMap fun q => A.map fun a => old*q+a

theorem mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor)
    (A : List ℕ) (hA : k % old ∈ A) : k % (old*factor) ∈ lifts old factor A := by
  have hm : k % (old*factor) < old*factor := Nat.mod_lt k (Nat.mul_pos ho hf)
  have hq : k % (old*factor) / old < factor := (Nat.div_lt_iff_lt_mul ho).mpr (by simpa [Nat.mul_comm] using hm)
  apply List.mem_flatMap.mpr
  refine ⟨k % (old*factor) / old, List.mem_range.mpr hq, ?_⟩
  apply List.mem_map.mpr
  refine ⟨k % old, hA, ?_⟩
  have he := Nat.mod_add_div (k % (old*factor)) old
  rw [Nat.mod_mod_of_dvd k (dvd_mul_right old factor)] at he
  omega

theorem sieve_step (p t old factor : ℕ) [NeZero p] (v : State ℤ)
    (A B : List ℕ) (ht : t ∣ old*factor) (ho : 0 < old) (hf : 0 < factor)
    (hperiod : step^[t] (castState p v) = castState p v)
    (hcheck : ∀ j ∈ lifts old factor A,
      squareResidue p ((step^[j % t] (castState p v)).1) → j ∈ B)
    (k : ℕ) (hs : IsSquare (value v k)) (hA : k % old ∈ A) : k % (old*factor) ∈ B := by
  have hp := square_constraint p t v hperiod k hs
  have hh := hcheck (k % (old*factor)) (mem_lifts old factor k ho hf A hA)
  rw [Nat.mod_mod_of_dvd k ht] at hh
  exact hh hp

end A126326Squares

namespace A126326Squares
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def seed0 : State ℤ := (752, 145844, 31452032)
theorem nonsquare0 (k : ℕ) : ¬ IsSquare (value seed0 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 3 1 1 1 seed0 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed1 : State ℤ := (1618, 354982, 76680442)
theorem nonsquare1 (k : ℕ) : ¬ IsSquare (value seed1 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 16 4 1 4 seed1 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed2 : State ℤ := (1968, 449052, 97061928)
theorem nonsquare2 (k : ℕ) : ¬ IsSquare (value seed2 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 9 1 1 1 seed2 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed3 : State ℤ := (5090, 1095722, 236646434)
theorem nonsquare3 (k : ℕ) : ¬ IsSquare (value seed3 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 16 2 1 2 seed3 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed4 : State ℤ := (6594, 1387410, 299550498)
theorem nonsquare4 (k : ℕ) : ¬ IsSquare (value seed4 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 16 1 1 1 seed4 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed5 : State ℤ := (15620, 3381236, 730320788)
theorem nonsquare5 (k : ℕ) : ¬ IsSquare (value seed5 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 3 1 1 1 seed5 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed6 : State ℤ := (19556, 4279340, 924444644)
theorem nonsquare6 (k : ℕ) : ¬ IsSquare (value seed6 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 3 1 1 1 seed6 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed7 : State ℤ := (48364, 10435396, 2253866428)
theorem nonsquare7 (k : ℕ) : ¬ IsSquare (value seed7 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 20 ∈ ([0,2,3,5,9,11,15,16,17,18,19] : List ℕ) :=
    sieve_step 41 20 1 20 seed7 [0] [0,2,3,5,9,11,15,16,17,18,19]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 20 ∈ ([2,5,11,15,17] : List ℕ) :=
    sieve_step 251 20 20 1 seed7 [0,2,3,5,9,11,15,16,17,18,19] [2,5,11,15,17]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 60 ∈ ([15,17,25,31,35,42,45] : List ℕ) :=
    sieve_step 1061 60 20 3 seed7 [2,5,11,15,17] [15,17,25,31,35,42,45]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 240 ∈ ([15,17,25,31,35,42,75,91,95,135,165,197,211,215,222] : List ℕ) :=
    sieve_step 17 48 60 4 seed7 [15,17,25,31,35,42,45] [15,17,25,31,35,42,75,91,95,135,165,197,211,215,222]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  have h5 : k % 480 ∈ ([17,25,165,197,257,265,405,437] : List ℕ) :=
    sieve_step 256 32 240 2 seed7 [15,17,25,31,35,42,75,91,95,135,165,197,211,215,222] [17,25,165,197,257,265,405,437]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h4
  have h6 : k % 480 ∈ ([257] : List ℕ) :=
    sieve_step 31 160 480 1 seed7 [17,25,165,197,257,265,405,437] [257]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h5
  have h7 : k % 5280 ∈ ([257,737,1697,2657,3617,4577,5057] : List ℕ) :=
    sieve_step 331 165 480 11 seed7 [257] [257,737,1697,2657,3617,4577,5057]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h6
  have h8 : k % 5280 ∈ ([257,1697,3617] : List ℕ) :=
    sieve_step 109 220 5280 1 seed7 [257,737,1697,2657,3617,4577,5057] [257,1697,3617]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h7
  have h9 : k % 89760 ∈ ([1697,3617,5537,6977,10817,12257,17537,28097,30017,35297,37217,42497,47777,53057,54497,58337,59777,61697,66977,68897,72257,77537,82817,86177] : List ℕ) :=
    sieve_step 137 34 5280 17 seed7 [257,1697,3617] [1697,3617,5537,6977,10817,12257,17537,28097,30017,35297,37217,42497,47777,53057,54497,58337,59777,61697,66977,68897,72257,77537,82817,86177]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h8
  have h10 : k % 89760 ∈ ([1697,42497,66977] : List ℕ) :=
    sieve_step 12241 408 89760 1 seed7 [1697,3617,5537,6977,10817,12257,17537,28097,30017,35297,37217,42497,47777,53057,54497,58337,59777,61697,66977,68897,72257,77537,82817,86177] [1697,42497,66977]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h9
  have h11 : k % 89760 ∈ ([] : List ℕ) :=
    sieve_step 373 561 89760 1 seed7 [1697,42497,66977] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h10
  simpa only [List.not_mem_nil] using h11

def seed8 : State ℤ := (61552, 13210216, 2852967424)
theorem nonsquare8 (k : ℕ) : ¬ IsSquare (value seed8 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 20 ∈ ([1,4,9,10,12,19] : List ℕ) :=
    sieve_step 41 20 1 20 seed8 [0] [1,4,9,10,12,19]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 20 ∈ ([1,4,9,10,19] : List ℕ) :=
    sieve_step 251 20 20 1 seed8 [1,4,9,10,12,19] [1,4,9,10,19]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 160 ∈ ([4,10,84,130] : List ℕ) :=
    sieve_step 256 32 20 8 seed8 [1,4,9,10,19] [4,10,84,130]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 480 ∈ ([4,84,170,244,324] : List ℕ) :=
    sieve_step 17 48 160 3 seed8 [4,10,84,130] [4,84,170,244,324]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  have h5 : k % 1440 ∈ ([4,244,484,724,964,1204] : List ℕ) :=
    sieve_step 19 45 480 3 seed8 [4,84,170,244,324] [4,244,484,724,964,1204]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h4
  have h6 : k % 15840 ∈ ([1444,1924,2164,2404,4084,4564,4804,5044,6724,7204,7444,7684,9364,9844,10084,10324,12004,12484,12724,12964,14644,15124,15364,15604] : List ℕ) :=
    sieve_step 397 66 1440 11 seed8 [4,244,484,724,964,1204] [1444,1924,2164,2404,4084,4564,4804,5044,6724,7204,7444,7684,9364,9844,10084,10324,12004,12484,12724,12964,14644,15124,15364,15604]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h5
  have h7 : k % 15840 ∈ ([1444,2404,4084,5044,6724,7684,9364,10324,12004,12964,14644,15604] : List ℕ) :=
    sieve_step 89 220 15840 1 seed8 [1444,1924,2164,2404,4084,4564,4804,5044,6724,7204,7444,7684,9364,9844,10084,10324,12004,12484,12724,12964,14644,15124,15364,15604] [1444,2404,4084,5044,6724,7684,9364,10324,12004,12964,14644,15604]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h6
  have h8 : k % 15840 ∈ ([] : List ℕ) :=
    sieve_step 109 220 15840 1 seed8 [1444,2404,4084,5044,6724,7684,9364,10324,12004,12964,14644,15604] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h7
  simpa only [List.not_mem_nil] using h8

def seed9 : State ℤ := (149028, 32204292, 6955723140)
theorem nonsquare9 (k : ℕ) : ¬ IsSquare (value seed9 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 9 1 1 1 seed9 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed10 : State ℤ := (188140, 40762972, 8804612428)
theorem nonsquare10 (k : ℕ) : ¬ IsSquare (value seed10 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 16 1 1 1 seed10 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed11 : State ℤ := (460272, 99387696, 21466270416)
theorem nonsquare11 (k : ℕ) : ¬ IsSquare (value seed11 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 9 1 1 1 seed11 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

end A126326Squares
namespace A126326Squares

def baseStep (v : State ℤ) : State ℤ := (v.2.1, v.2.2, 2*v.2.2+4*v.2.1-2*v.1)
def scale (a : ℤ) (v : State ℤ) : State ℤ := (a*v.1,a*v.2.1,a*v.2.2)
def blockStep (v : State ℤ) : State ℤ :=
  (-11*v.1+18*v.2.1+18*v.2.2,-36*v.1+61*v.2.1+54*v.2.2,
   -108*v.1+180*v.2.1+169*v.2.2)

theorem base_six (v : State ℤ) : baseStep^[6] v = scale 4 (blockStep v) := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply, baseStep, scale, blockStep]
  ring_nf
  simp

theorem block_scale (a : ℤ) (v : State ℤ) : blockStep (scale a v) = scale a (blockStep v) := by
  rcases v with ⟨x,y,z⟩
  simp only [blockStep, scale, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem scale_scale (a b : ℤ) (v : State ℤ) : scale a (scale b v) = scale (a*b) v := by
  rcases v with ⟨x,y,z⟩
  simp [scale, mul_assoc]

theorem base_blocks (k : ℕ) (v : State ℤ) :
    baseStep^[6*k] v = scale (4^k) (blockStep^[k] v) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [show 6*(k+1)=6+6*k by omega, Function.iterate_add_apply, ih, base_six,
      block_scale, scale_scale, Function.iterate_succ_apply', pow_succ']

def observe (v : State ℤ) : State ℤ := (v.1,(blockStep v).1,(blockStep (blockStep v)).1)

theorem observe_step : Function.Semiconj observe blockStep step := by
  intro v
  rcases v with ⟨x,y,z⟩
  simp only [observe, blockStep, step, Prod.mk.injEq]
  ring_nf
  simp

theorem first_blocks (k : ℕ) (v : State ℤ) :
    (baseStep^[6*k] v).1 = 4^k * value (observe v) k := by
  rw [base_blocks]
  have h := congrArg (fun v : State ℤ => v.1) (observe_step.iterate_right k v)
  change (blockStep^[k] v).1 = value (observe v) k at h
  exact congrArg (fun x => 4^k*x) h

theorem nonsquare_scaled (k : ℕ) (z : ℤ) (hz : ¬ IsSquare z) : ¬ IsSquare (4^k*z) := by
  intro h
  apply hz
  apply Rat.isSquare_intCast_iff.mp
  have hq : IsSquare ((4:ℚ)^k*(z:ℚ)) := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using Rat.isSquare_intCast_iff.mpr h
  have h4 : IsSquare ((4:ℚ)^k) := by
    refine ⟨(2:ℚ)^k,?_⟩
    rw [← mul_pow]
    norm_num
  have hd := hq.div h4
  simpa using hd

def tail (n : ℕ) : ℤ :=
  (baseStep^[n/2] (if n % 2 = 0 then (752,1968,6594) else (1618,5090,15620))).1

def tailSeed (r : ℕ) : State ℤ :=
  baseStep^[r/2] (if r % 2 = 0 then (752,1968,6594) else (1618,5090,15620))

theorem tail_blocks (r k : ℕ) : tail (r+12*k) = 4^k * value (observe (tailSeed r)) k := by
  unfold tail
  have hm : (r+12*k)%2 = r%2 := by omega
  have hd : (r+12*k)/2 = 6*k+r/2 := by omega
  rw [hm, hd, Function.iterate_add_apply, first_blocks]
  rfl

end A126326Squares

namespace A126326Squares

theorem tail_shift (n j : ℕ) : tail (n+2*j) =
    (baseStep^[j] (baseStep^[n/2]
      (if n%2=0 then (752,1968,6594) else (1618,5090,15620)))).1 := by
  unfold tail
  rw [show (n+2*j)%2=n%2 by omega, show (n+2*j)/2=j+n/2 by omega,
    Function.iterate_add_apply]

theorem tail_recurrence (n : ℕ) :
    tail (n+6) = 2*tail (n+4)+4*tail (n+2)-2*tail n := by
  have h2 := tail_shift n 1
  have h4 := tail_shift n 2
  have h6 := tail_shift n 3
  simp only [mul_one, Nat.reduceMul] at h2 h4 h6
  rw [h2,h4,h6]
  simp [Function.iterate_succ_apply, baseStep, tail]

end A126326Squares

namespace A126326Squares

theorem nonsquare_tail_residue (r : Fin 12) (k : ℕ) : ¬ IsSquare (tail (r.val+12*k)) := by
  fin_cases r <;> rw [tail_blocks] <;> apply nonsquare_scaled
  · change ¬ IsSquare (value seed0 k)
    exact nonsquare0 k
  · change ¬ IsSquare (value seed1 k)
    exact nonsquare1 k
  · change ¬ IsSquare (value seed2 k)
    exact nonsquare2 k
  · change ¬ IsSquare (value seed3 k)
    exact nonsquare3 k
  · change ¬ IsSquare (value seed4 k)
    exact nonsquare4 k
  · change ¬ IsSquare (value seed5 k)
    exact nonsquare5 k
  · change ¬ IsSquare (value seed6 k)
    exact nonsquare6 k
  · change ¬ IsSquare (value seed7 k)
    exact nonsquare7 k
  · change ¬ IsSquare (value seed8 k)
    exact nonsquare8 k
  · change ¬ IsSquare (value seed9 k)
    exact nonsquare9 k
  · change ¬ IsSquare (value seed10 k)
    exact nonsquare10 k
  · change ¬ IsSquare (value seed11 k)
    exact nonsquare11 k

theorem nonsquare_tail (n : ℕ) : ¬ IsSquare (tail n) := by
  have h := nonsquare_tail_residue ⟨n%12,Nat.mod_lt n (by decide)⟩ (n/12)
  simpa only [Nat.mod_add_div] using h

theorem tail_ne_even_power (n k : ℕ) (x : ℤ) : tail n ≠ x^(2*k) := by
  intro he
  apply nonsquare_tail n
  rw [he]
  apply Even.isSquare_pow
  exact ⟨k,by omega⟩

end A126326Squares

namespace A126326Powers
open A126326Squares (State castState lifts mem_lifts)

def step {R : Type*} [Ring R] (c v : State R) : State R :=
  (v.2.1,v.2.2,c.2.2*v.2.2+c.2.1*v.2.1+c.1*v.1)

theorem cast_step (p : ℕ) (c : State ℤ) :
    Function.Semiconj (castState p) (step c) (step (castState p c)) := by
  intro v
  simp [castState,step]

def value (c v : State ℤ) (k : ℕ) : ℤ := ((step c)^[k] v).1

def IsPower (q : ℕ) (z : ℤ) : Prop := ∃ x : ℤ, z=x^q

def powerResidue (q p : ℕ) (z : ZMod p) : Prop :=
  ∃ x ∈ Finset.range p, (x : ZMod p)^q=z

instance (q p : ℕ) (z : ZMod p) : Decidable (powerResidue q p z) := by
  unfold powerResidue
  infer_instance

theorem power_constraint (q p t : ℕ) [NeZero p] (c v : State ℤ)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (k : ℕ) (hs : IsPower q (value c v k)) :
    powerResidue q p (((step (castState p c))^[k%t] (castState p v)).1) := by
  have hp : Function.IsPeriodicPt (step (castState p c)) t (castState p v) := hperiod
  rw [hp.iterate_mod_apply k]
  have he := congrArg (fun z : State (ZMod p) => z.1) ((cast_step p c).iterate_right k v)
  change (value c v k : ZMod p) = ((step (castState p c))^[k] (castState p v)).1 at he
  rw [← he]
  rcases hs with ⟨x,hx⟩
  refine ⟨(x : ZMod p).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
  simp only [ZMod.natCast_zmod_val]
  rw [hx, Int.cast_pow]

theorem sieve_step (q p t old factor : ℕ) [NeZero p] (c v : State ℤ)
    (A B : List ℕ) (ht : t ∣ old*factor) (ho : 0 < old) (hf : 0 < factor)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (hcheck : ∀ j ∈ lifts old factor A,
      powerResidue q p (((step (castState p c))^[j%t] (castState p v)).1) → j ∈ B)
    (k : ℕ) (hs : IsPower q (value c v k)) (hA : k % old ∈ A) : k % (old*factor) ∈ B := by
  have hp := power_constraint q p t c v hperiod k hs
  have hh := hcheck (k % (old*factor)) (mem_lifts old factor k ho hf A hA)
  rw [Nat.mod_mod_of_dvd k ht] at hh
  exact hh hp

theorem nonpower_scaled (q : ℕ) (hq : q ≠ 0) (b z : ℤ) (hb : b ≠ 0)
    (hz : ¬ IsPower q z) : ¬ IsPower q (b^q*z) := by
  rintro ⟨x,hx⟩
  have hd : b^q ∣ x^q := ⟨z,hx.symm⟩
  obtain ⟨y,hy⟩ := (Int.pow_dvd_pow_iff hq).mp hd
  apply hz
  refine ⟨y,?_⟩
  rw [hy,mul_pow] at hx
  exact mul_left_cancel₀ (pow_ne_zero q hb) hx

end A126326Powers
namespace A126326Powers
open A126326Squares (State)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def coeff3 : State ℤ := (-1,16597,3169)

def seed3_0 : State ℤ := (752, 2139670, 6793051316)
theorem nonpower3_0 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_0 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([1] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_0 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 6 ∈ ([1,3,5] : List ℕ) :=
    sieve_step 3 27 6 2 3 coeff3 seed3_0 [1] [1,3,5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 24 ∈ ([] : List ℕ) :=
    sieve_step 3 32 8 6 4 coeff3 seed3_0 [1,3,5] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed3_1 : State ℤ := (1618, 5217698, 16561925134)
theorem nonpower3_1 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_1 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_1 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_2 : State ℤ := (1968, 6605108, 20964231348)
theorem nonpower3_2 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_2 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([1] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_2 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 6 ∈ ([1,3,5] : List ℕ) :=
    sieve_step 3 27 6 2 3 coeff3 seed3_2 [1] [1,3,5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 30 ∈ ([3,13,23] : List ℕ) :=
    sieve_step 3 19 30 6 5 coeff3 seed3_2 [1,3,5] [3,13,23]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 60 ∈ ([3,23,43] : List ℕ) :=
    sieve_step 3 61 20 30 2 coeff3 seed3_2 [3,13,23] [3,23,43]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  have h5 : k % 240 ∈ ([3,23,43,83,103,123,163,183,203] : List ℕ) :=
    sieve_step 3 32 16 60 4 coeff3 seed3_2 [3,23,43] [3,23,43,83,103,123,163,183,203]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h4
  have h6 : k % 960 ∈ ([3,23,103,123,203,243,323,343,423,443,523,563,643,663,743,763,843,883] : List ℕ) :=
    sieve_step 3 31 320 240 4 coeff3 seed3_2 [3,23,43,83,103,123,163,183,203] [3,23,103,123,203,243,323,343,423,443,523,563,643,663,743,763,843,883]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h5
  have h7 : k % 6720 ∈ ([23,103,323,423,443,643,663,883,983,1163,1203,1283,1483,1703,1723,1843,2043,2123,2263,2343,2563,2663,2683,2883,2903,3123,3223,3403,3443,3523,3723,3943,3963,4083,4283,4363,4503,4583,4803,4903,4923,5123,5143,5363,5463,5643,5683,5763,5963,6183,6203,6323,6523,6603] : List ℕ) :=
    sieve_step 3 13 56 960 7 coeff3 seed3_2 [3,23,103,123,203,243,323,343,423,443,523,563,643,663,743,763,843,883] [23,103,323,423,443,643,663,883,983,1163,1203,1283,1483,1703,1723,1843,2043,2123,2263,2343,2563,2663,2683,2883,2903,3123,3223,3403,3443,3523,3723,3943,3963,4083,4283,4363,4503,4583,4803,4903,4923,5123,5143,5363,5463,5643,5683,5763,5963,6183,6203,6323,6523,6603]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h6
  have h8 : k % 13440 ∈ ([103,423,1203,1283,1703,2263,2343,2683,3123,3223,4283,4583,4903,5683,5763,6183,6743,6823,7163,7603,7703,8763,9063,9383,10163,10243,10663,11223,11303,11643,12083,12183,13243] : List ℕ) :=
    sieve_step 3 127 896 6720 2 coeff3 seed3_2 [23,103,323,423,443,643,663,883,983,1163,1203,1283,1483,1703,1723,1843,2043,2123,2263,2343,2563,2663,2683,2883,2903,3123,3223,3403,3443,3523,3723,3943,3963,4083,4283,4363,4503,4583,4803,4903,4923,5123,5143,5363,5463,5643,5683,5763,5963,6183,6203,6323,6523,6603] [103,423,1203,1283,1703,2263,2343,2683,3123,3223,4283,4583,4903,5683,5763,6183,6743,6823,7163,7603,7703,8763,9063,9383,10163,10243,10663,11223,11303,11643,12083,12183,13243]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h7
  have h9 : k % 147840 ∈ ([2343,2683,3123,3223,5763,6743,6823,7703,9063,9383,10163,11223,13243,13863,19623,20603,21043,23683,25083,25523,26983,28083,28163,31163,31463,32563,33703,34583,35643,37543,38103,40743,42023,51623,51963,52403,52503,55043,56023,56103,56983,58343,58663,59443,60503,62523,63143,68903,69883,70323,72963,74363,74803,76263,77363,77443,80443,80743,81843,82983,83863,84923,86823,87383,90023,91303,100903,101243,101683,101783,104323,105303,105383,106263,107623,107943,108723,109783,111803,112423,118183,119163,119603,122243,123643,124083,125543,126643,126723,129723,130023,131123,132263,133143,134203,136103,136663,139303,140583] : List ℕ) :=
    sieve_step 3 397 44 13440 11 coeff3 seed3_2 [103,423,1203,1283,1703,2263,2343,2683,3123,3223,4283,4583,4903,5683,5763,6183,6743,6823,7163,7603,7703,8763,9063,9383,10163,10243,10663,11223,11303,11643,12083,12183,13243] [2343,2683,3123,3223,5763,6743,6823,7703,9063,9383,10163,11223,13243,13863,19623,20603,21043,23683,25083,25523,26983,28083,28163,31163,31463,32563,33703,34583,35643,37543,38103,40743,42023,51623,51963,52403,52503,55043,56023,56103,56983,58343,58663,59443,60503,62523,63143,68903,69883,70323,72963,74363,74803,76263,77363,77443,80443,80743,81843,82983,83863,84923,86823,87383,90023,91303,100903,101243,101683,101783,104323,105303,105383,106263,107623,107943,108723,109783,111803,112423,118183,119163,119603,122243,123643,124083,125543,126643,126723,129723,130023,131123,132263,133143,134203,136103,136663,139303,140583]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h8
  have h10 : k % 147840 ∈ ([] : List ℕ) :=
    sieve_step 3 331 110 147840 1 coeff3 seed3_2 [2343,2683,3123,3223,5763,6743,6823,7703,9063,9383,10163,11223,13243,13863,19623,20603,21043,23683,25083,25523,26983,28083,28163,31163,31463,32563,33703,34583,35643,37543,38103,40743,42023,51623,51963,52403,52503,55043,56023,56103,56983,58343,58663,59443,60503,62523,63143,68903,69883,70323,72963,74363,74803,76263,77363,77443,80443,80743,81843,82983,83863,84923,86823,87383,90023,91303,100903,101243,101683,101783,104323,105303,105383,106263,107623,107943,108723,109783,111803,112423,118183,119163,119603,122243,123643,124083,125543,126643,126723,129723,130023,131123,132263,133143,134203,136103,136663,139303,140583] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h9
  simp only [List.not_mem_nil] at h10

def seed3_3 : State ℤ := (5090, 16102146, 51112259114)
theorem nonpower3_3 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_3 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_3 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_4 : State ℤ := (6594, 20381486, 64698361746)
theorem nonpower3_4 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_4 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_4 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_5 : State ℤ := (15620, 49693848, 157739083556)
theorem nonpower3_5 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_5 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_5 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_6 : State ℤ := (19556, 62904064, 199667546252)
theorem nonpower3_6 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_6 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([0] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_6 [0] [0]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 3 32 4 2 2 coeff3 seed3_6 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed3_7 : State ℤ := (48364, 153360884, 486803353300)
theorem nonpower3_7 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_7 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_7 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_8 : State ℤ := (61552, 194123856, 616200076792)
theorem nonpower3_8 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_8 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([0] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_8 [0] [0]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 6 ∈ ([0,2,4] : List ℕ) :=
    sieve_step 3 27 6 2 3 coeff3 seed3_8 [0] [0,2,4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 24 ∈ ([2,4,6,10,12,14,18,20,22] : List ℕ) :=
    sieve_step 3 32 8 6 4 coeff3 seed3_8 [0,2,4] [2,4,6,10,12,14,18,20,22]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 120 ∈ ([2,14,18,20,22,28,34,36,38,42,54,58,60,62,68,74,76,78,82,94,98,100,102,108,114,116,118] : List ℕ) :=
    sieve_step 3 61 20 24 5 coeff3 seed3_8 [2,4,6,10,12,14,18,20,22] [2,14,18,20,22,28,34,36,38,42,54,58,60,62,68,74,76,78,82,94,98,100,102,108,114,116,118]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  have h5 : k % 120 ∈ ([2,20,22,42,60,62,82,100,102] : List ℕ) :=
    sieve_step 3 19 30 120 1 coeff3 seed3_8 [2,14,18,20,22,28,34,36,38,42,54,58,60,62,68,74,76,78,82,94,98,100,102,108,114,116,118] [2,20,22,42,60,62,82,100,102]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h4
  have h6 : k % 840 ∈ ([2,60,62,102,140,162,180,182,242,282,340,342,382,420,442,460,462,522,562,620,622,662,700,722,740,742,802] : List ℕ) :=
    sieve_step 3 13 56 120 7 coeff3 seed3_8 [2,20,22,42,60,62,82,100,102] [2,60,62,102,140,162,180,182,242,282,340,342,382,420,442,460,462,522,562,620,622,662,700,722,740,742,802]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h5
  have h7 : k % 6720 ∈ ([2,62,102,140,340,382,460,742,980,1002,1022,1180,1282,1300,1642,1740,1820,1922,1962,2022,2140,2242,2302,2342,2380,2580,2622,2700,2982,3220,3242,3262,3420,3522,3540,3882,3980,4060,4162,4202,4262,4380,4482,4542,4582,4620,4820,4862,4940,5222,5460,5482,5502,5660,5762,5780,6122,6220,6300,6402,6442,6502,6620] : List ℕ) :=
    sieve_step 3 31 320 840 8 coeff3 seed3_8 [2,60,62,102,140,162,180,182,242,282,340,342,382,420,442,460,462,522,562,620,622,662,700,722,740,742,802] [2,62,102,140,340,382,460,742,980,1002,1022,1180,1282,1300,1642,1740,1820,1922,1962,2022,2140,2242,2302,2342,2380,2580,2622,2700,2982,3220,3242,3262,3420,3522,3540,3882,3980,4060,4162,4202,4262,4380,4482,4542,4582,4620,4820,4862,4940,5222,5460,5482,5502,5660,5762,5780,6122,6220,6300,6402,6442,6502,6620]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h6
  have h8 : k % 13440 ∈ ([2,62,140,980,1180,1642,1922,2022,2140,3262,4060,4380,4482,4542,4620,5460,5660,6122,6402,6502,6620,7742,8540,8860,8962,9022,9100,9940,10140,10602,10882,10982,11100,12222,13020,13340] : List ℕ) :=
    sieve_step 3 127 896 6720 2 coeff3 seed3_8 [2,62,102,140,340,382,460,742,980,1002,1022,1180,1282,1300,1642,1740,1820,1922,1962,2022,2140,2242,2302,2342,2380,2580,2622,2700,2982,3220,3242,3262,3420,3522,3540,3882,3980,4060,4162,4202,4262,4380,4482,4542,4582,4620,4820,4862,4940,5222,5460,5482,5502,5660,5762,5780,6122,6220,6300,6402,6442,6502,6620] [2,62,140,980,1180,1642,1922,2022,2140,3262,4060,4380,4482,4542,4620,5460,5660,6122,6402,6502,6620,7742,8540,8860,8962,9022,9100,9940,10140,10602,10882,10982,11100,12222,13020,13340]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h7
  have h9 : k % 147840 ∈ ([2,4380,4542,4620,5460,6402,6620,8540,8860,9022,9940,10140,13020,13442,15580,17820,18060,18900,19100,19942,20060,21980,22462,23380,23580,24422,25662,26460,27020,28522,29020,30142,31260,31500,32340,32540,33002,33500,35420,37020,37762,37862,40220,40460,42242,42460,43582,44700,44802,44940,45780,45980,46442,48860,49282,53660,53822,53900,54740,55682,55900,57820,58140,58302,59220,59420,62300,62722,64860,67100,67340,68180,68380,69222,69340,71260,71742,72660,72860,73702,74942,75740,76300,77802,78300,79422,80540,80780,81620,81820,82282,82780,84700,86300,87042,87142,89500,89740,91522,91740,92862,93980,94082,94220,95060,95260,95722,98140,98562,102940,103102,103180,104020,104962,105180,107100,107420,107582,108500,108700,111580,112002,114140,116380,116620,117460,117660,118502,118620,120540,121022,121940,122140,122982,124222,125020,125580,127082,127580,128702,129820,130060,130900,131100,131562,132060,133980,135580,136322,136422,138780,139020,140802,141020,142142,143260,143362,143500,144340,144540,145002,147420] : List ℕ) :=
    sieve_step 3 397 44 13440 11 coeff3 seed3_8 [2,62,140,980,1180,1642,1922,2022,2140,3262,4060,4380,4482,4542,4620,5460,5660,6122,6402,6502,6620,7742,8540,8860,8962,9022,9100,9940,10140,10602,10882,10982,11100,12222,13020,13340] [2,4380,4542,4620,5460,6402,6620,8540,8860,9022,9940,10140,13020,13442,15580,17820,18060,18900,19100,19942,20060,21980,22462,23380,23580,24422,25662,26460,27020,28522,29020,30142,31260,31500,32340,32540,33002,33500,35420,37020,37762,37862,40220,40460,42242,42460,43582,44700,44802,44940,45780,45980,46442,48860,49282,53660,53822,53900,54740,55682,55900,57820,58140,58302,59220,59420,62300,62722,64860,67100,67340,68180,68380,69222,69340,71260,71742,72660,72860,73702,74942,75740,76300,77802,78300,79422,80540,80780,81620,81820,82282,82780,84700,86300,87042,87142,89500,89740,91522,91740,92862,93980,94082,94220,95060,95260,95722,98140,98562,102940,103102,103180,104020,104962,105180,107100,107420,107582,108500,108700,111580,112002,114140,116380,116620,117460,117660,118502,118620,120540,121022,121940,122140,122982,124222,125020,125580,127082,127580,128702,129820,130060,130900,131100,131562,132060,133980,135580,136322,136422,138780,139020,140802,141020,142142,143260,143362,143500,144340,144540,145002,147420]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h8
  have h10 : k % 147840 ∈ ([9940,13020,20060,23580,31500,44700,59220,62300,69340,72860,80780,93980,108500,111580,118620,122140,130060,143260] : List ℕ) :=
    sieve_step 3 331 110 147840 1 coeff3 seed3_8 [2,4380,4542,4620,5460,6402,6620,8540,8860,9022,9940,10140,13020,13442,15580,17820,18060,18900,19100,19942,20060,21980,22462,23380,23580,24422,25662,26460,27020,28522,29020,30142,31260,31500,32340,32540,33002,33500,35420,37020,37762,37862,40220,40460,42242,42460,43582,44700,44802,44940,45780,45980,46442,48860,49282,53660,53822,53900,54740,55682,55900,57820,58140,58302,59220,59420,62300,62722,64860,67100,67340,68180,68380,69222,69340,71260,71742,72660,72860,73702,74942,75740,76300,77802,78300,79422,80540,80780,81620,81820,82282,82780,84700,86300,87042,87142,89500,89740,91522,91740,92862,93980,94082,94220,95060,95260,95722,98140,98562,102940,103102,103180,104020,104962,105180,107100,107420,107582,108500,108700,111580,112002,114140,116380,116620,117460,117660,118502,118620,120540,121022,121940,122140,122982,124222,125020,125580,127082,127580,128702,129820,130060,130900,131100,131562,132060,133980,135580,136322,136422,138780,139020,140802,141020,142142,143260,143362,143500,144340,144540,145002,147420] [9940,13020,20060,23580,31500,44700,59220,62300,69340,72860,80780,93980,108500,111580,118620,122140,130060,143260]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h9
  have h11 : k % 147840 ∈ ([] : List ℕ) :=
    sieve_step 3 109 440 147840 1 coeff3 seed3_8 [9940,13020,20060,23580,31500,44700,59220,62300,69340,72860,80780,93980,108500,111580,118620,122140,130060,143260] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h10
  simp only [List.not_mem_nil] at h11

def seed3_9 : State ℤ := (149028, 473292868, 1502338522596)
theorem nonpower3_9 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_9 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_9 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_10 : State ℤ := (188140, 599100996, 1901673615100)
theorem nonpower3_10 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_10 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_10 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_11 : State ℤ := (460272, 1460641576, 4636412291280)
theorem nonpower3_11 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_11 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_11 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_12 : State ℤ := (583376, 1848889288, 5868812444864)
theorem nonpower3_12 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_12 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([1] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_12 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 4 ∈ ([1,3] : List ℕ) :=
    sieve_step 3 32 4 2 2 coeff3 seed3_12 [1] [1,3]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 12 ∈ ([1,3,5,7,9,11] : List ℕ) :=
    sieve_step 3 27 6 4 3 coeff3 seed3_12 [1,3] [1,3,5,7,9,11]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 60 ∈ ([1,3,5,7,11,15,21,23,25,27,31,35,41,43,45,47,51,55] : List ℕ) :=
    sieve_step 3 61 20 12 5 coeff3 seed3_12 [1,3,5,7,9,11] [1,3,5,7,11,15,21,23,25,27,31,35,41,43,45,47,51,55]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  have h5 : k % 60 ∈ ([3,5,15,23,25,35,43,45,55] : List ℕ) :=
    sieve_step 3 19 30 60 1 coeff3 seed3_12 [1,3,5,7,11,15,21,23,25,27,31,35,41,43,45,47,51,55] [3,5,15,23,25,35,43,45,55]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h4
  have h6 : k % 660 ∈ ([15,23,25,43,65,75,95,103,155,163,175,183,235,243,245,263,285,295,315,323,375,383,395,403,455,463,465,483,505,515,535,543,595,603,615,623] : List ℕ) :=
    sieve_step 3 397 44 60 11 coeff3 seed3_12 [3,5,15,23,25,35,43,45,55] [15,23,25,43,65,75,95,103,155,163,175,183,235,243,245,263,285,295,315,323,375,383,395,403,455,463,465,483,505,515,535,543,595,603,615,623]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h5
  have h7 : k % 660 ∈ ([15,23,43,103,155,163,183,235,243,263,323,375,383,403,455,463,483,543,595,603,623] : List ℕ) :=
    sieve_step 3 331 110 660 1 coeff3 seed3_12 [15,23,25,43,65,75,95,103,155,163,175,183,235,243,245,263,285,295,315,323,375,383,395,403,455,463,465,483,505,515,535,543,595,603,615,623] [15,23,43,103,155,163,183,235,243,263,323,375,383,403,455,463,483,543,595,603,623]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h6
  have h8 : k % 1320 ∈ ([103,243,263,403,543,683,703,843,983,1123,1143,1283] : List ℕ) :=
    sieve_step 3 109 440 660 2 coeff3 seed3_12 [15,23,43,103,155,163,183,235,243,263,323,375,383,403,455,463,483,543,595,603,623] [103,243,263,403,543,683,703,843,983,1123,1143,1283]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h7
  have h9 : k % 2640 ∈ ([243,543,683,1123,1423,1563,2003,2303,2443] : List ℕ) :=
    sieve_step 3 199 2640 1320 2 coeff3 seed3_12 [103,243,263,403,543,683,703,843,983,1123,1143,1283] [243,543,683,1123,1423,1563,2003,2303,2443]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h8
  have h10 : k % 10560 ∈ ([1123,2303,2883,4643,5823,6403,8163,9343,9923] : List ℕ) :=
    sieve_step 3 31 320 2640 4 coeff3 seed3_12 [243,543,683,1123,1423,1563,2003,2303,2443] [1123,2303,2883,4643,5823,6403,8163,9343,9923]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h9
  have h11 : k % 73920 ∈ ([1123,6403,8163,12863,13443,16383,18723,19903,20483,25763,31043,32803,37503,38083,41023,43363,44543,45123,50403,55683,57443,62143,62723,65663,68003,69183,69763] : List ℕ) :=
    sieve_step 3 13 56 10560 7 coeff3 seed3_12 [1123,2303,2883,4643,5823,6403,8163,9343,9923] [1123,6403,8163,12863,13443,16383,18723,19903,20483,25763,31043,32803,37503,38083,41023,43363,44543,45123,50403,55683,57443,62143,62723,65663,68003,69183,69763]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h10
  have h12 : k % 73920 ∈ ([1123,12863,13443,25763,37503,38083,50403,62143,62723] : List ℕ) :=
    sieve_step 3 43 616 73920 1 coeff3 seed3_12 [1123,6403,8163,12863,13443,16383,18723,19903,20483,25763,31043,32803,37503,38083,41023,43363,44543,45123,50403,55683,57443,62143,62723,65663,68003,69183,69763] [1123,12863,13443,25763,37503,38083,50403,62143,62723]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h11
  have h13 : k % 147840 ∈ ([] : List ℕ) :=
    sieve_step 3 127 896 73920 2 coeff3 seed3_12 [1123,12863,13443,25763,37503,38083,50403,62143,62723] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h12
  simp only [List.not_mem_nil] at h13

def seed3_13 : State ℤ := (1419928, 4507732856, 14308571966344)
theorem nonpower3_13 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_13 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_13 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_14 : State ℤ := (1796208, 5705934848, 18111919196544)
theorem nonpower3_14 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_14 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([1] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_14 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 4 ∈ ([1] : List ℕ) :=
    sieve_step 3 32 4 2 2 coeff3 seed3_14 [1] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 12 ∈ ([1,5,9] : List ℕ) :=
    sieve_step 3 27 6 4 3 coeff3 seed3_14 [1] [1,5,9]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 60 ∈ ([1,9,13,21,29,33,41,49,53] : List ℕ) :=
    sieve_step 3 61 20 12 5 coeff3 seed3_14 [1,5,9] [1,9,13,21,29,33,41,49,53]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  have h5 : k % 60 ∈ ([1,21,41] : List ℕ) :=
    sieve_step 3 19 30 60 1 coeff3 seed3_14 [1,9,13,21,29,33,41,49,53] [1,21,41]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h4
  have h6 : k % 660 ∈ ([61,81,141,181,201,281,301,361,401,421,501,521,581,621,641] : List ℕ) :=
    sieve_step 3 397 44 60 11 coeff3 seed3_14 [1,21,41] [61,81,141,181,201,281,301,361,401,421,501,521,581,621,641]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h5
  have h7 : k % 660 ∈ ([141,361,581] : List ℕ) :=
    sieve_step 3 331 110 660 1 coeff3 seed3_14 [61,81,141,181,201,281,301,361,401,421,501,521,581,621,641] [141,361,581]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h6
  have h8 : k % 1320 ∈ ([141,581,1021] : List ℕ) :=
    sieve_step 3 109 440 660 2 coeff3 seed3_14 [141,361,581] [141,581,1021]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h7
  have h9 : k % 2640 ∈ ([] : List ℕ) :=
    sieve_step 3 199 2640 1320 2 coeff3 seed3_14 [141,581,1021] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h8
  simp only [List.not_mem_nil] at h9

def seed3_15 : State ℤ := (4382888, 13911446280, 44158116052616)
theorem nonpower3_15 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_15 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([0] : List ℕ) :=
    sieve_step 3 32 1 1 1 coeff3 seed3_15 [0] [0]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_15 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed3_16 : State ℤ := (5549640, 17609224856, 55895740942344)
theorem nonpower3_16 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_16 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_16 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed3_17 : State ℤ := (13524944, 42932540832, 136277695388048)
theorem nonpower3_17 (k : ℕ) : ¬ IsPower 3 (value coeff3 seed3_17 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 3 9 2 1 2 coeff3 seed3_17 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def coeff5 : State ℤ := (-1,10799185,685573)

def seed5_0 : State ℤ := (752, 462222322, 316895236401620)
theorem nonpower5_0 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_0 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([0,3] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_0 [0] [0,3]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([0] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_0 [0,3] [0]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 24 ∈ ([] : List ℕ) :=
    sieve_step 5 61 12 8 3 coeff5 seed5_0 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_1 : State ℤ := (1618, 1126933214, 772612578575542)
theorem nonpower5_1 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_1 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([7] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_1 [0] [7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_1 [7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_2 : State ℤ := (1968, 1426483712, 977979958465164)
theorem nonpower5_2 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_2 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([0,1,4] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_2 [0] [0,1,4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([0,1] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_2 [0,1,4] [0,1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 24 ∈ ([] : List ℕ) :=
    sieve_step 5 61 12 8 3 coeff5 seed5_2 [0,1] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_3 : State ℤ := (5090, 3477861570, 2384383009843946)
theorem nonpower5_3 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_3 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([4,5] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_3 [0] [4,5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([4] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_3 [4,5] [4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 24 ∈ ([] : List ℕ) :=
    sieve_step 5 61 12 8 3 coeff5 seed5_3 [4] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_4 : State ℤ := (6594, 4402306214, 3018173482647186)
theorem nonpower5_4 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_4 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_4 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed5_5 : State ℤ := (15620, 10733135208, 7358516409421460)
theorem nonpower5_5 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_5 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([0,5,6] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_5 [0] [0,5,6]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_5 [0,5,6] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_6 : State ℤ := (19556, 13586102632, 9314476326351788)
theorem nonpower5_6 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_6 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([0,2,3] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_6 [0] [0,2,3]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_6 [0,2,3] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_7 : State ℤ := (48364, 33123850268, 22709339701067620)
theorem nonpower5_7 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_7 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([1,2,7] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_7 [0] [1,2,7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([2] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_7 [1,2,7] [2]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 24 ∈ ([] : List ℕ) :=
    sieve_step 5 61 12 8 3 coeff5 seed5_7 [2] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_8 : State ℤ := (61552, 41928462696, 28745686666361992)
theorem nonpower5_8 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_8 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([2] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_8 [0] [2]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_8 [2] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_9 : State ℤ := (149028, 102224518228, 70083979020133188)
theorem nonpower5_9 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_9 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([2,6] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_9 [0] [2,6]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_9 [2,6] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_10 : State ℤ := (188140, 129396723492, 88712931672836764)
theorem nonpower5_10 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_10 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([0,5] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_10 [0] [0,5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_10 [0,5] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_11 : State ℤ := (460272, 315478167112, 216288284025693936)
theorem nonpower5_11 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_11 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([4] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_11 [0] [4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([4] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_11 [4] [4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 5 128 16 8 2 coeff5 seed5_11 [4] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_12 : State ℤ := (583376, 399335092504, 273779657358417920)
theorem nonpower5_12 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_12 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([1,5,6] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_12 [0] [1,5,6]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 128 8 8 1 coeff5 seed5_12 [1,5,6] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_13 : State ℤ := (1419928, 973606706600, 667493804729785384)
theorem nonpower5_13 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_13 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([1,2] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_13 [0] [1,2]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([2] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_13 [1,2] [2]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 5 128 16 8 2 coeff5 seed5_13 [2] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_14 : State ℤ := (1796208, 1232400153584, 844919668075458912)
theorem nonpower5_14 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_14 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_14 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed5_15 : State ℤ := (4382888, 3004677045192, 2059972787522080136)
theorem nonpower5_15 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_15 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([2,3,5] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_15 [0] [2,3,5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 128 8 8 1 coeff5 seed5_15 [2,3,5] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_16 : State ℤ := (5549640, 3803347230200, 2607532102238915976)
theorem nonpower5_16 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_16 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([0,5,7] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_16 [0] [0,5,7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 128 8 8 1 coeff5 seed5_16 [0,5,7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_17 : State ℤ := (13524944, 9272824582560, 6357344225911913936)
theorem nonpower5_17 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_17 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([4,6,7] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_17 [0] [4,6,7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([7] : List ℕ) :=
    sieve_step 5 128 8 8 1 coeff5 seed5_17 [4,6,7] [7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 8 ∈ ([7] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_17 [7] [7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 24 ∈ ([] : List ℕ) :=
    sieve_step 5 61 12 8 3 coeff5 seed5_17 [7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  simp only [List.not_mem_nil] at h4

def seed5_18 : State ℤ := (17117360, 11737624889728, 8047183562062831760)
theorem nonpower5_18 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_18 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([1,3] : List ℕ) :=
    sieve_step 5 128 4 1 4 coeff5 seed5_18 [0] [1,3]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([7] : List ℕ) :=
    sieve_step 5 41 8 4 2 coeff5 seed5_18 [1,3] [7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_18 [7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_19 : State ℤ := (41741584, 28617143932688, 19619591992452577648)
theorem nonpower5_19 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_19 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([3,7] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_19 [0] [3,7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 128 8 8 1 coeff5 seed5_19 [3,7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_20 : State ℤ := (52840864, 36223838393088, 24834656196930409600)
theorem nonpower5_20 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_20 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([2,5] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_20 [0] [2,5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([2] : List ℕ) :=
    sieve_step 5 128 8 8 1 coeff5 seed5_20 [2,5] [2]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_20 [2] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_21 : State ℤ := (128817168, 88316232105232, 60548615313508650768)
theorem nonpower5_21 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_21 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 5 128 4 1 4 coeff5 seed5_21 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed5_22 : State ℤ := (163051888, 111791481884688, 76642982437634314288)
theorem nonpower5_22 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_22 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 5 128 4 1 4 coeff5 seed5_22 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed5_23 : State ℤ := (397550784, 272555390776096, 186860910145003784256)
theorem nonpower5_23 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_23 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([1] : List ℕ) :=
    sieve_step 5 128 2 1 2 coeff5 seed5_23 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([7] : List ℕ) :=
    sieve_step 5 41 8 2 4 coeff5 seed5_23 [1] [7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_23 [7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_24 : State ℤ := (503232512, 345003067562272, 236530222538864603456)
theorem nonpower5_24 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_24 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([0,1,3] : List ℕ) :=
    sieve_step 5 128 4 1 4 coeff5 seed5_24 [0] [0,1,3]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 41 8 4 2 coeff5 seed5_24 [0,1,3] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed5_25 : State ℤ := (1226887072, 841141422107744, 576677097559137016288)
theorem nonpower5_25 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_25 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([0,1,2,3] : List ℕ) :=
    sieve_step 5 128 4 1 4 coeff5 seed5_25 [0] [0,1,2,3]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([0,2,7] : List ℕ) :=
    sieve_step 5 41 8 4 2 coeff5 seed5_25 [0,1,2,3] [0,2,7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_25 [0,2,7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_26 : State ℤ := (1552990848, 1064724385877120, 729963062434405644864)
theorem nonpower5_26 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_26 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([0,1] : List ℕ) :=
    sieve_step 5 128 4 1 4 coeff5 seed5_26 [0] [0,1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([4,5] : List ℕ) :=
    sieve_step 5 41 8 4 2 coeff5 seed5_26 [0,1] [4,5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_26 [4,5] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_27 : State ℤ := (3786342944, 2595871943109408, 1779700605071271868064)
theorem nonpower5_27 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_27 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([0] : List ℕ) :=
    sieve_step 5 128 1 1 1 coeff5 seed5_27 [0] [0]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([1,3,4] : List ℕ) :=
    sieve_step 5 41 8 1 8 coeff5 seed5_27 [0] [1,3,4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_27 [1,3,4] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_28 : State ℤ := (4792807968, 3285878078233952, 2252761050149001074976)
theorem nonpower5_28 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_28 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([0,1] : List ℕ) :=
    sieve_step 5 128 2 1 2 coeff5 seed5_28 [0] [0,1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 8 ∈ ([4] : List ℕ) :=
    sieve_step 5 41 8 2 4 coeff5 seed5_28 [0,1] [4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 5 251 8 8 1 coeff5 seed5_28 [4] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed5_29 : State ℤ := (11685132608, 8011198793097600, 5492387780089084232768)
theorem nonpower5_29 (k : ℕ) : ¬ IsPower 5 (value coeff5 seed5_29 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([1] : List ℕ) :=
    sieve_step 5 128 2 1 2 coeff5 seed5_29 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 6 ∈ ([] : List ℕ) :=
    sieve_step 5 61 3 2 3 coeff5 seed5_29 [1] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def coeff7 : State ℤ := (-1,7026634717,148077481)

def seed7_0 : State ℤ := (752, 99833773126, 14783138908679037716)
theorem nonpower7_0 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_0 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([11,15] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_0 [0] [11,15]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 128 ∈ ([] : List ℕ) :=
    sieve_step 7 512 128 16 8 coeff7 seed7_0 [11,15] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_1 : State ℤ := (1618, 243401676650, 36042318597446063518)
theorem nonpower7_1 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_1 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_1 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_2 : State ℤ := (1968, 308100038396, 45622691402150352804)
theorem nonpower7_2 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_2 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([1,5] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_2 [0] [1,5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 256 ∈ ([] : List ℕ) :=
    sieve_step 7 512 256 16 16 coeff7 seed7_2 [1,5] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_3 : State ℤ := (5090, 751169261298, 111231287816954491754)
theorem nonpower7_3 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_3 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 128 ∈ ([] : List ℕ) :=
    sieve_step 7 512 128 1 128 coeff7 seed7_3 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_4 : State ℤ := (6594, 950836807550, 140797565634312567186)
theorem nonpower7_4 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_4 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 128 ∈ ([] : List ℕ) :=
    sieve_step 7 512 128 1 128 coeff7 seed7_4 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_5 : State ℤ := (15620, 2318206145640, 343274236255567764548)
theorem nonpower7_5 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_5 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 128 ∈ ([] : List ℕ) :=
    sieve_step 7 512 128 1 128 coeff7 seed7_5 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_6 : State ℤ := (19556, 2934406222432, 434519619059868470156)
theorem nonpower7_6 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_6 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 40 ∈ ([2,17,25,30,38] : List ℕ) :=
    sieve_step 7 71 40 1 40 coeff7 seed7_6 [0] [2,17,25,30,38]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 320 ∈ ([] : List ℕ) :=
    sieve_step 7 512 64 40 8 coeff7 seed7_6 [2,17,25,30,38] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_7 : State ℤ := (48364, 7154285983172, 1059388986584061369076)
theorem nonpower7_7 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_7 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 128 ∈ ([] : List ℕ) :=
    sieve_step 7 512 128 1 128 coeff7 seed7_7 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_8 : State ℤ := (61552, 9055959598272, 1340984117852686503448)
theorem nonpower7_8 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_8 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([5] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_8 [0] [5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 128 ∈ ([] : List ℕ) :=
    sieve_step 7 127 128 16 8 coeff7 seed7_8 [5] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_9 : State ℤ := (149028, 22079058026308, 3269412342556484812836)
theorem nonpower7_9 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_9 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 64 ∈ ([] : List ℕ) :=
    sieve_step 7 512 64 1 64 coeff7 seed7_9 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_10 : State ℤ := (188140, 27947870471172, 4138451580676221753148)
theorem nonpower7_10 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_10 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 64 ∈ ([] : List ℕ) :=
    sieve_step 7 512 64 1 64 coeff7 seed7_10 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_11 : State ℤ := (460272, 68138847694024, 10089832158938079572880)
theorem nonpower7_11 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_11 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 64 ∈ ([] : List ℕ) :=
    sieve_step 7 512 64 1 64 coeff7 seed7_11 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_12 : State ℤ := (583376, 86250766890568, 12771800394643452579776)
theorem nonpower7_12 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_12 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([8,11] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_12 [0] [8,11]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 32 ∈ ([] : List ℕ) :=
    sieve_step 7 512 32 16 2 coeff7 seed7_12 [8,11] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_13 : State ℤ := (1419928, 210285355526936, 31138535714933975658952)
theorem nonpower7_13 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_13 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 64 ∈ ([] : List ℕ) :=
    sieve_step 7 512 64 1 64 coeff7 seed7_13 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_14 : State ℤ := (1796208, 266181096469280, 39415438876286419165248)
theorem nonpower7_14 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_14 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([0,4] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_14 [0] [0,4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 64 ∈ ([] : List ℕ) :=
    sieve_step 7 512 64 16 4 coeff7 seed7_14 [0,4] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_15 : State ℤ := (4382888, 648967985777352, 96097575380507299983752)
theorem nonpower7_15 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_15 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_15 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_16 : State ℤ := (5549640, 821469519558488, 121641176169794205143304)
theorem nonpower7_16 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_16 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 32 ∈ ([] : List ℕ) :=
    sieve_step 7 512 32 1 32 coeff7 seed7_16 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_17 : State ℤ := (13524944, 2002799698274400, 296569629302874343457552)
theorem nonpower7_17 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_17 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 32 ∈ ([] : List ℕ) :=
    sieve_step 7 512 32 1 32 coeff7 seed7_17 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_18 : State ℤ := (17117360, 2535161891212960, 375400507055447181788048)
theorem nonpower7_18 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_18 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([2,5,7] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_18 [0] [2,5,7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 16 ∈ ([7] : List ℕ) :=
    sieve_step 7 512 16 16 1 coeff7 seed7_18 [2,5,7] [7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 80 ∈ ([] : List ℕ) :=
    sieve_step 7 71 40 16 5 coeff7 seed7_18 [7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed7_19 : State ℤ := (41741584, 6180900628604336, 915252488697909935532208)
theorem nonpower7_19 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_19 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 32 ∈ ([] : List ℕ) :=
    sieve_step 7 512 32 1 32 coeff7 seed7_19 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_20 : State ℤ := (52840864, 7823839667721312, 1158534841037498345818816)
theorem nonpower7_20 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_20 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([6,8,9,10] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_20 [0] [6,8,9,10]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 80 ∈ ([38,70] : List ℕ) :=
    sieve_step 7 71 40 16 5 coeff7 seed7_20 [6,8,9,10] [38,70]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 4240 ∈ ([70,230,470,630,918,1078,1318,1478,2230,2310,2630,3078,3158,3350,3478,4198] : List ℕ) :=
    sieve_step 7 743 106 80 53 coeff7 seed7_20 [38,70] [70,230,470,630,918,1078,1318,1478,2230,2310,2630,3078,3158,3350,3478,4198]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 12720 ∈ ([] : List ℕ) :=
    sieve_step 7 211 3180 4240 3 coeff7 seed7_20 [70,230,470,630,918,1078,1318,1478,2230,2310,2630,3078,3158,3350,3478,4198] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  simp only [List.not_mem_nil] at h4

def seed7_21 : State ℤ := (128817168, 19075064078751568, 2824588343846302644927120)
theorem nonpower7_21 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_21 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 512 16 1 16 coeff7 seed7_21 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_22 : State ℤ := (163051888, 24145387861177488, 3575389357957197008503216)
theorem nonpower7_22 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_22 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 512 16 1 16 coeff7 seed7_22 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_23 : State ℤ := (397550784, 58868131275371680, 8717047383878496345067968)
theorem nonpower7_23 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_23 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 512 16 1 16 coeff7 seed7_23 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_24 : State ℤ := (503232512, 74515810610814304, 11034117065953493036705600)
theorem nonpower7_24 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_24 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([0] : List ℕ) :=
    sieve_step 7 512 8 1 8 coeff7 seed7_24 [0] [0]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 113 16 8 2 coeff7 seed7_24 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_25 : State ℤ := (1226887072, 181674717608540960, 26901943165746383398780000)
theorem nonpower7_25 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_25 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 512 16 1 16 coeff7 seed7_25 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_26 : State ℤ := (1552990848, 229965493330895936, 34052721881660777415786432)
theorem nonpower7_26 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_26 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([0,13] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_26 [0] [0,13]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 16 ∈ ([0] : List ℕ) :=
    sieve_step 7 512 16 16 1 coeff7 seed7_26 [0,13] [0]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 848 ∈ ([32,160,176,528,704,736] : List ℕ) :=
    sieve_step 7 743 106 16 53 coeff7 seed7_26 [0] [32,160,176,528,704,736]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 12720 ∈ ([] : List ℕ) :=
    sieve_step 7 211 3180 848 15 coeff7 seed7_26 [32,160,176,528,704,736] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  simp only [List.not_mem_nil] at h4

def seed7_27 : State ℤ := (3786342944, 560671832161065504, 83022899179314146887977632)
theorem nonpower7_27 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_27 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 7 512 8 1 8 coeff7 seed7_27 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_28 : State ℤ := (4792807968, 709703453382694112, 105091133311221132961388832)
theorem nonpower7_28 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_28 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 7 512 8 1 8 coeff7 seed7_28 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_29 : State ℤ := (11685132608, 1730306272205551488, 256219476253856834680939328)
theorem nonpower7_29 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_29 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_29 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_30 : State ℤ := (14791114304, 2190237258867343360, 324324920017178389512512192)
theorem nonpower7_30 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_30 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([11,15] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_30 [0] [11,15]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 80 ∈ ([31] : List ℕ) :=
    sieve_step 7 71 40 16 5 coeff7 seed7_30 [11,15] [31]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 1520 ∈ ([431] : List ℕ) :=
    sieve_step 7 49 38 80 19 coeff7 seed7_30 [31] [431]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 10640 ∈ ([] : List ℕ) :=
    sieve_step 7 9311 1330 1520 7 coeff7 seed7_30 [431] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  simp only [List.not_mem_nil] at h4

def seed7_31 : State ℤ := (36061862848, 5339950437838283072, 790726662893477490116229184)
theorem nonpower7_31 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_31 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 7 512 8 1 8 coeff7 seed7_31 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_32 : State ℤ := (45647478784, 6759357344603671296, 1000908929515919756039006848)
theorem nonpower7_32 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_32 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([7,10,12] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_32 [0] [7,10,12]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 80 ∈ ([55] : List ℕ) :=
    sieve_step 7 71 40 16 5 coeff7 seed7_32 [7,10,12] [55]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 880 ∈ ([] : List ℕ) :=
    sieve_step 7 43 88 80 11 coeff7 seed7_32 [55] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed7_33 : State ℤ := (111291570240, 16479782300176641088, 2440285432443754025180260416)
theorem nonpower7_33 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_33 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 7 512 4 1 4 coeff7 seed7_33 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_34 : State ℤ := (140873798848, 20860256817911327808, 3088935272478110804205284800)
theorem nonpower7_34 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_34 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 7 512 4 1 4 coeff7 seed7_34 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_35 : State ℤ := (343460326656, 50858753807295311488, 7531038563953704341463558912)
theorem nonpower7_35 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_35 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([1] : List ℕ) :=
    sieve_step 7 512 2 1 2 coeff7 seed7_35 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 113 16 2 8 coeff7 seed7_35 [1] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_36 : State ℤ := (434755284224, 64377468496502654080, 9532856422985543853541572608)
theorem nonpower7_36 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_36 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([15] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_36 [0] [15]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 128 ∈ ([] : List ℕ) :=
    sieve_step 7 127 128 16 8 coeff7 seed7_36 [15] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_37 : State ℤ := (1059963208576, 156956735939620621184, 23241765531895469803415701120)
theorem nonpower7_37 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_37 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 38 ∈ ([] : List ℕ) :=
    sieve_step 7 49 38 1 38 coeff7 seed7_37 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed7_38 : State ℤ := (1341710806272, 198677249575443276800, 29419636076851691411826270720)
theorem nonpower7_38 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_38 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([1,2] : List ℕ) :=
    sieve_step 7 512 4 1 4 coeff7 seed7_38 [0] [1,2]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 7 113 16 4 4 coeff7 seed7_38 [1,2] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_39 : State ℤ := (3271184583296, 484388922508069206144, 71727114454718248922325117056)
theorem nonpower7_39 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_39 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([7] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_39 [0] [7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 80 ∈ ([] : List ℕ) :=
    sieve_step 7 71 40 16 5 coeff7 seed7_39 [7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed7_40 : State ℤ := (4140695151744, 613143859501074514304, 90792827300689336629408262272)
theorem nonpower7_40 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_40 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([2,5] : List ℕ) :=
    sieve_step 7 113 16 1 16 coeff7 seed7_40 [0] [2,5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 80 ∈ ([5] : List ℕ) :=
    sieve_step 7 71 40 16 5 coeff7 seed7_40 [2,5] [5]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 1360 ∈ ([1205] : List ℕ) :=
    sieve_step 7 239 1360 80 17 coeff7 seed7_40 [5] [1205]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 4080 ∈ ([] : List ℕ) :=
    sieve_step 7 2857 204 1360 3 coeff7 seed7_40 [1205] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  simp only [List.not_mem_nil] at h4

def seed7_41 : State ℤ := (10095301347584, 1494887281160030274048, 221359213909110968375385920768)
theorem nonpower7_41 (k : ℕ) : ¬ IsPower 7 (value coeff7 seed7_41 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([1] : List ℕ) :=
    sieve_step 7 512 2 1 2 coeff7 seed7_41 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 16 ∈ ([7] : List ℕ) :=
    sieve_step 7 113 16 2 8 coeff7 seed7_41 [1] [7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 304 ∈ ([119] : List ℕ) :=
    sieve_step 7 49 38 16 19 coeff7 seed7_41 [7] [119]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 2128 ∈ ([727,1031] : List ℕ) :=
    sieve_step 7 11173 532 304 7 coeff7 seed7_41 [119] [727,1031]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  have h5 : k % 8512 ∈ ([] : List ℕ) :=
    sieve_step 7 3137 448 2128 4 coeff7 seed7_41 [727,1031] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h4
  simp only [List.not_mem_nil] at h5

end A126326Powers
namespace A126326Powers
open A126326Squares (State scale scale_scale baseStep tail tailSeed)

def dStep (v : State ℤ) : State ℤ :=
  (-v.1+2*v.2.1+v.2.2,-2*v.1+3*v.2.1+4*v.2.2,-8*v.1+14*v.2.1+11*v.2.2)

def block3 (v : State ℤ) : State ℤ :=
  (-169*v.1+284*v.2.1+259*v.2.2,-518*v.1+867*v.2.1+802*v.2.2,
    -1604*v.1+2690*v.2.1+2471*v.2.2)
def block5 (v : State ℤ) : State ℤ :=
  (-36337*v.1+60902*v.2.1+56065*v.2.2,-112130*v.1+187923*v.2.1+173032*v.2.2,
    -346064*v.1+579998*v.2.1+533987*v.2.2)

theorem base_three (v : State ℤ) : baseStep^[3] v = scale 2 (dStep v) := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply,baseStep,scale,dStep]
  ring_nf
  simp

theorem d_scale (a : ℤ) (v : State ℤ) : dStep (scale a v) = scale a (dStep v) := by
  rcases v with ⟨x,y,z⟩
  simp only [dStep,scale,Prod.mk.injEq]
  ring_nf
  simp

theorem blocks (f g : State ℤ → State ℤ) (s : ℕ) (c : ℤ)
    (hbase : ∀ v, f^[s] v = scale c (g v))
    (hscale : ∀ a v, g (scale a v) = scale a (g v)) (k : ℕ) (v : State ℤ) :
    f^[s*k] v = scale (c^k) (g^[k] v) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [show s*(k+1)=s+s*k by ring,Function.iterate_add_apply,ih,hbase,hscale,
      scale_scale,Function.iterate_succ_apply',pow_succ']

theorem d_three (v : State ℤ) : dStep^[3] v = block3 v := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply,dStep,block3]
  ring_nf
  simp

theorem d_five (v : State ℤ) : dStep^[5] v = block5 v := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply,dStep,block5]
  ring_nf
  simp

theorem base_nine (v : State ℤ) : baseStep^[9] v = scale 8 (block3 v) := by
  have h := blocks baseStep dStep 3 2 base_three d_scale 3 v
  simpa [d_three] using h

theorem base_fifteen (v : State ℤ) : baseStep^[15] v = scale 32 (block5 v) := by
  have h := blocks baseStep dStep 3 2 base_three d_scale 5 v
  simpa [d_five] using h

theorem block3_scale (a : ℤ) (v : State ℤ) : block3 (scale a v) = scale a (block3 v) := by
  rcases v with ⟨x,y,z⟩
  simp only [block3,scale,Prod.mk.injEq]
  ring_nf
  simp

theorem block5_scale (a : ℤ) (v : State ℤ) : block5 (scale a v) = scale a (block5 v) := by
  rcases v with ⟨x,y,z⟩
  simp only [block5,scale,Prod.mk.injEq]
  ring_nf
  simp

def observe (b : State ℤ → State ℤ) (v : State ℤ) : State ℤ := (v.1,(b v).1,(b (b v)).1)

theorem observe3 : Function.Semiconj (observe block3) block3 (step coeff3) := by
  intro v
  rcases v with ⟨x,y,z⟩
  simp only [observe,block3,step,coeff3,Prod.mk.injEq]
  ring_nf
  simp

theorem observe5 : Function.Semiconj (observe block5) block5 (step coeff5) := by
  intro v
  rcases v with ⟨x,y,z⟩
  simp only [observe,block5,step,coeff5,Prod.mk.injEq]
  ring_nf
  simp

theorem first_blocks (b : State ℤ → State ℤ) (c : State ℤ) (s : ℕ) (a : ℤ)
    (hbase : ∀ v, baseStep^[s] v = scale a (b v))
    (hscale : ∀ a v, b (scale a v) = scale a (b v))
    (hobs : Function.Semiconj (observe b) b (step c)) (k : ℕ) (v : State ℤ) :
    (baseStep^[s*k] v).1 = a^k*value c (observe b v) k := by
  rw [blocks baseStep b s a hbase hscale]
  have h := congrArg (fun v : State ℤ => v.1) (hobs.iterate_right k v)
  change (b^[k] v).1 = value c (observe b v) k at h
  exact congrArg (fun x => a^k*x) h

theorem tail_blocks3 (r k : ℕ) :
    tail (r+18*k) = 8^k*value coeff3 (observe block3 (tailSeed r)) k := by
  unfold tail
  rw [show (r+18*k)%2=r%2 by omega,show (r+18*k)/2=9*k+r/2 by omega,
    Function.iterate_add_apply,first_blocks block3 coeff3 9 8 base_nine block3_scale observe3]
  rfl

theorem tail_blocks5 (r k : ℕ) :
    tail (r+30*k) = 32^k*value coeff5 (observe block5 (tailSeed r)) k := by
  unfold tail
  rw [show (r+30*k)%2=r%2 by omega,show (r+30*k)/2=15*k+r/2 by omega,
    Function.iterate_add_apply,first_blocks block5 coeff5 15 32 base_fifteen block5_scale observe5]
  rfl

end A126326Powers

namespace A126326Powers
open A126326Squares (State scale baseStep tail tailSeed)
def block7 (v : State ℤ) : State ℤ := ((-7847785)*v.1+(13152656)*v.2.1+(12109627)*v.2.2,(-24219254)*v.1+(40590723)*v.2.1+(37371910)*v.2.2,(-74743820)*v.1+(125268386)*v.2.1+(115334543)*v.2.2)

theorem d_seven (v : State ℤ) : dStep^[7] v = block7 v := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply,dStep,block7]
  ring_nf
  simp

theorem base_twentyone (v : State ℤ) : baseStep^[21] v = scale 128 (block7 v) := by
  have h := blocks baseStep dStep 3 2 base_three d_scale 7 v
  simpa [d_seven] using h

theorem block7_scale (a : ℤ) (v : State ℤ) : block7 (scale a v) = scale a (block7 v) := by
  rcases v with ⟨x,y,z⟩
  simp only [block7,scale,Prod.mk.injEq]
  ring_nf
  simp

theorem observe7 : Function.Semiconj (observe block7) block7 (step coeff7) := by
  intro v
  rcases v with ⟨x,y,z⟩
  simp only [observe,block7,step,coeff7,Prod.mk.injEq]
  ring_nf
  simp

theorem tail_blocks7 (r k : ℕ) :
    tail (r+42*k) = 128^k*value coeff7 (observe block7 (tailSeed r)) k := by
  unfold tail
  rw [show (r+42*k)%2=r%2 by omega,show (r+42*k)/2=21*k+r/2 by omega,
    Function.iterate_add_apply,first_blocks block7 coeff7 21 128 base_twentyone block7_scale observe7]
  rfl

end A126326Powers
namespace A126326Powers
open A126326Squares (tail)

theorem pow_comm (q k : ℕ) : ((2:ℤ)^q)^k = ((2:ℤ)^k)^q := by
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

theorem nonpower_tail_residue3 (r : Fin 18) (k : ℕ) : ¬ IsPower 3 (tail (r.val+18*k)) := by
  have hp : (8:ℤ)^k = ((2:ℤ)^k)^3 := by simpa only [Int.reducePow] using pow_comm 3 k
  fin_cases r <;> rw [tail_blocks3,hp] <;>
    apply nonpower_scaled 3 (by decide) ((2:ℤ)^k) _ (pow_ne_zero k (by decide))
  · change ¬ IsPower 3 (value coeff3 seed3_0 k)
    exact nonpower3_0 k
  · change ¬ IsPower 3 (value coeff3 seed3_1 k)
    exact nonpower3_1 k
  · change ¬ IsPower 3 (value coeff3 seed3_2 k)
    exact nonpower3_2 k
  · change ¬ IsPower 3 (value coeff3 seed3_3 k)
    exact nonpower3_3 k
  · change ¬ IsPower 3 (value coeff3 seed3_4 k)
    exact nonpower3_4 k
  · change ¬ IsPower 3 (value coeff3 seed3_5 k)
    exact nonpower3_5 k
  · change ¬ IsPower 3 (value coeff3 seed3_6 k)
    exact nonpower3_6 k
  · change ¬ IsPower 3 (value coeff3 seed3_7 k)
    exact nonpower3_7 k
  · change ¬ IsPower 3 (value coeff3 seed3_8 k)
    exact nonpower3_8 k
  · change ¬ IsPower 3 (value coeff3 seed3_9 k)
    exact nonpower3_9 k
  · change ¬ IsPower 3 (value coeff3 seed3_10 k)
    exact nonpower3_10 k
  · change ¬ IsPower 3 (value coeff3 seed3_11 k)
    exact nonpower3_11 k
  · change ¬ IsPower 3 (value coeff3 seed3_12 k)
    exact nonpower3_12 k
  · change ¬ IsPower 3 (value coeff3 seed3_13 k)
    exact nonpower3_13 k
  · change ¬ IsPower 3 (value coeff3 seed3_14 k)
    exact nonpower3_14 k
  · change ¬ IsPower 3 (value coeff3 seed3_15 k)
    exact nonpower3_15 k
  · change ¬ IsPower 3 (value coeff3 seed3_16 k)
    exact nonpower3_16 k
  · change ¬ IsPower 3 (value coeff3 seed3_17 k)
    exact nonpower3_17 k

theorem nonpower_tail3 (n : ℕ) : ¬ IsPower 3 (tail n) := by
  have h := nonpower_tail_residue3 ⟨n%18,Nat.mod_lt n (by decide)⟩ (n/18)
  simpa only [Nat.mod_add_div] using h

theorem tail_ne_power_multiple3 (n k : ℕ) (x : ℤ) : tail n ≠ x^(3*k) := by
  intro he
  apply nonpower_tail3 n
  refine ⟨x^k,?_⟩
  rw [he,← pow_mul,Nat.mul_comm]

theorem nonpower_tail_residue5 (r : Fin 30) (k : ℕ) : ¬ IsPower 5 (tail (r.val+30*k)) := by
  have hp : (32:ℤ)^k = ((2:ℤ)^k)^5 := by simpa only [Int.reducePow] using pow_comm 5 k
  fin_cases r <;> rw [tail_blocks5,hp] <;>
    apply nonpower_scaled 5 (by decide) ((2:ℤ)^k) _ (pow_ne_zero k (by decide))
  · change ¬ IsPower 5 (value coeff5 seed5_0 k)
    exact nonpower5_0 k
  · change ¬ IsPower 5 (value coeff5 seed5_1 k)
    exact nonpower5_1 k
  · change ¬ IsPower 5 (value coeff5 seed5_2 k)
    exact nonpower5_2 k
  · change ¬ IsPower 5 (value coeff5 seed5_3 k)
    exact nonpower5_3 k
  · change ¬ IsPower 5 (value coeff5 seed5_4 k)
    exact nonpower5_4 k
  · change ¬ IsPower 5 (value coeff5 seed5_5 k)
    exact nonpower5_5 k
  · change ¬ IsPower 5 (value coeff5 seed5_6 k)
    exact nonpower5_6 k
  · change ¬ IsPower 5 (value coeff5 seed5_7 k)
    exact nonpower5_7 k
  · change ¬ IsPower 5 (value coeff5 seed5_8 k)
    exact nonpower5_8 k
  · change ¬ IsPower 5 (value coeff5 seed5_9 k)
    exact nonpower5_9 k
  · change ¬ IsPower 5 (value coeff5 seed5_10 k)
    exact nonpower5_10 k
  · change ¬ IsPower 5 (value coeff5 seed5_11 k)
    exact nonpower5_11 k
  · change ¬ IsPower 5 (value coeff5 seed5_12 k)
    exact nonpower5_12 k
  · change ¬ IsPower 5 (value coeff5 seed5_13 k)
    exact nonpower5_13 k
  · change ¬ IsPower 5 (value coeff5 seed5_14 k)
    exact nonpower5_14 k
  · change ¬ IsPower 5 (value coeff5 seed5_15 k)
    exact nonpower5_15 k
  · change ¬ IsPower 5 (value coeff5 seed5_16 k)
    exact nonpower5_16 k
  · change ¬ IsPower 5 (value coeff5 seed5_17 k)
    exact nonpower5_17 k
  · change ¬ IsPower 5 (value coeff5 seed5_18 k)
    exact nonpower5_18 k
  · change ¬ IsPower 5 (value coeff5 seed5_19 k)
    exact nonpower5_19 k
  · change ¬ IsPower 5 (value coeff5 seed5_20 k)
    exact nonpower5_20 k
  · change ¬ IsPower 5 (value coeff5 seed5_21 k)
    exact nonpower5_21 k
  · change ¬ IsPower 5 (value coeff5 seed5_22 k)
    exact nonpower5_22 k
  · change ¬ IsPower 5 (value coeff5 seed5_23 k)
    exact nonpower5_23 k
  · change ¬ IsPower 5 (value coeff5 seed5_24 k)
    exact nonpower5_24 k
  · change ¬ IsPower 5 (value coeff5 seed5_25 k)
    exact nonpower5_25 k
  · change ¬ IsPower 5 (value coeff5 seed5_26 k)
    exact nonpower5_26 k
  · change ¬ IsPower 5 (value coeff5 seed5_27 k)
    exact nonpower5_27 k
  · change ¬ IsPower 5 (value coeff5 seed5_28 k)
    exact nonpower5_28 k
  · change ¬ IsPower 5 (value coeff5 seed5_29 k)
    exact nonpower5_29 k

theorem nonpower_tail5 (n : ℕ) : ¬ IsPower 5 (tail n) := by
  have h := nonpower_tail_residue5 ⟨n%30,Nat.mod_lt n (by decide)⟩ (n/30)
  simpa only [Nat.mod_add_div] using h

theorem tail_ne_power_multiple5 (n k : ℕ) (x : ℤ) : tail n ≠ x^(5*k) := by
  intro he
  apply nonpower_tail5 n
  refine ⟨x^k,?_⟩
  rw [he,← pow_mul,Nat.mul_comm]

theorem nonpower_tail_residue7 (r : Fin 42) (k : ℕ) : ¬ IsPower 7 (tail (r.val+42*k)) := by
  have hp : (128:ℤ)^k = ((2:ℤ)^k)^7 := by simpa only [Int.reducePow] using pow_comm 7 k
  fin_cases r <;> rw [tail_blocks7,hp] <;>
    apply nonpower_scaled 7 (by decide) ((2:ℤ)^k) _ (pow_ne_zero k (by decide))
  · change ¬ IsPower 7 (value coeff7 seed7_0 k)
    exact nonpower7_0 k
  · change ¬ IsPower 7 (value coeff7 seed7_1 k)
    exact nonpower7_1 k
  · change ¬ IsPower 7 (value coeff7 seed7_2 k)
    exact nonpower7_2 k
  · change ¬ IsPower 7 (value coeff7 seed7_3 k)
    exact nonpower7_3 k
  · change ¬ IsPower 7 (value coeff7 seed7_4 k)
    exact nonpower7_4 k
  · change ¬ IsPower 7 (value coeff7 seed7_5 k)
    exact nonpower7_5 k
  · change ¬ IsPower 7 (value coeff7 seed7_6 k)
    exact nonpower7_6 k
  · change ¬ IsPower 7 (value coeff7 seed7_7 k)
    exact nonpower7_7 k
  · change ¬ IsPower 7 (value coeff7 seed7_8 k)
    exact nonpower7_8 k
  · change ¬ IsPower 7 (value coeff7 seed7_9 k)
    exact nonpower7_9 k
  · change ¬ IsPower 7 (value coeff7 seed7_10 k)
    exact nonpower7_10 k
  · change ¬ IsPower 7 (value coeff7 seed7_11 k)
    exact nonpower7_11 k
  · change ¬ IsPower 7 (value coeff7 seed7_12 k)
    exact nonpower7_12 k
  · change ¬ IsPower 7 (value coeff7 seed7_13 k)
    exact nonpower7_13 k
  · change ¬ IsPower 7 (value coeff7 seed7_14 k)
    exact nonpower7_14 k
  · change ¬ IsPower 7 (value coeff7 seed7_15 k)
    exact nonpower7_15 k
  · change ¬ IsPower 7 (value coeff7 seed7_16 k)
    exact nonpower7_16 k
  · change ¬ IsPower 7 (value coeff7 seed7_17 k)
    exact nonpower7_17 k
  · change ¬ IsPower 7 (value coeff7 seed7_18 k)
    exact nonpower7_18 k
  · change ¬ IsPower 7 (value coeff7 seed7_19 k)
    exact nonpower7_19 k
  · change ¬ IsPower 7 (value coeff7 seed7_20 k)
    exact nonpower7_20 k
  · change ¬ IsPower 7 (value coeff7 seed7_21 k)
    exact nonpower7_21 k
  · change ¬ IsPower 7 (value coeff7 seed7_22 k)
    exact nonpower7_22 k
  · change ¬ IsPower 7 (value coeff7 seed7_23 k)
    exact nonpower7_23 k
  · change ¬ IsPower 7 (value coeff7 seed7_24 k)
    exact nonpower7_24 k
  · change ¬ IsPower 7 (value coeff7 seed7_25 k)
    exact nonpower7_25 k
  · change ¬ IsPower 7 (value coeff7 seed7_26 k)
    exact nonpower7_26 k
  · change ¬ IsPower 7 (value coeff7 seed7_27 k)
    exact nonpower7_27 k
  · change ¬ IsPower 7 (value coeff7 seed7_28 k)
    exact nonpower7_28 k
  · change ¬ IsPower 7 (value coeff7 seed7_29 k)
    exact nonpower7_29 k
  · change ¬ IsPower 7 (value coeff7 seed7_30 k)
    exact nonpower7_30 k
  · change ¬ IsPower 7 (value coeff7 seed7_31 k)
    exact nonpower7_31 k
  · change ¬ IsPower 7 (value coeff7 seed7_32 k)
    exact nonpower7_32 k
  · change ¬ IsPower 7 (value coeff7 seed7_33 k)
    exact nonpower7_33 k
  · change ¬ IsPower 7 (value coeff7 seed7_34 k)
    exact nonpower7_34 k
  · change ¬ IsPower 7 (value coeff7 seed7_35 k)
    exact nonpower7_35 k
  · change ¬ IsPower 7 (value coeff7 seed7_36 k)
    exact nonpower7_36 k
  · change ¬ IsPower 7 (value coeff7 seed7_37 k)
    exact nonpower7_37 k
  · change ¬ IsPower 7 (value coeff7 seed7_38 k)
    exact nonpower7_38 k
  · change ¬ IsPower 7 (value coeff7 seed7_39 k)
    exact nonpower7_39 k
  · change ¬ IsPower 7 (value coeff7 seed7_40 k)
    exact nonpower7_40 k
  · change ¬ IsPower 7 (value coeff7 seed7_41 k)
    exact nonpower7_41 k

theorem nonpower_tail7 (n : ℕ) : ¬ IsPower 7 (tail n) := by
  have h := nonpower_tail_residue7 ⟨n%42,Nat.mod_lt n (by decide)⟩ (n/42)
  simpa only [Nat.mod_add_div] using h

theorem tail_ne_power_multiple7 (n k : ℕ) (x : ℤ) : tail n ≠ x^(7*k) := by
  intro he
  apply nonpower_tail7 n
  refine ⟨x^k,?_⟩
  rw [he,← pow_mul,Nat.mul_comm]

end A126326Powers

namespace A126326Powers

theorem power_exponent_coprime (n k : ℕ) (x : ℤ)
    (h : A126326Squares.tail n = x^k) : k.Coprime 210 := by
  have h2 : ¬2 ∣ k := by
    rintro ⟨j,rfl⟩
    exact A126326Squares.tail_ne_even_power n j x h
  have h3 : ¬3 ∣ k := by
    rintro ⟨j,rfl⟩
    exact tail_ne_power_multiple3 n j x h
  have h5 : ¬5 ∣ k := by
    rintro ⟨j,rfl⟩
    exact tail_ne_power_multiple5 n j x h
  have h7 : ¬7 ∣ k := by
    rintro ⟨j,rfl⟩
    exact tail_ne_power_multiple7 n j x h
  apply Nat.Coprime.symm
  change (2*(3*(5*7))).Coprime k
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨Nat.prime_two.coprime_iff_not_dvd.mpr h2,
    (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3,
    (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5,
    (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr h7⟩

end A126326Powers

#print axioms A126326WellDefined.a_strictMono
#print axioms A126326Squares.nonsquare_tail
#print axioms A126326Powers.power_exponent_coprime
