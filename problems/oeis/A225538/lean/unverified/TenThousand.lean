import Mathlib

/-!
# OEIS A225538: reverse-and-add-one process, least n with no palindrome

Source: https://oeis.org/A225538
Credit: @max-otc

Claim (Peter J. C. Moses): the least n with a(n) = 0 are 1895, 1985, 2894, 2984, 3893, 3983.
Stated as: for every n ≤ 3983, a(n) = 0 holds iff n is one of these six numbers.
Conventions: offset 0; n_1 = f(n), n_m = f(n_{m-1}) with f(k) = k+1 + rev(k+1); a(n) is the least m ≥ 1
with n_m a palindrome in base 10, or 0 if there is none.
-/

namespace OMA.S_oeis_a225538

/-- Decimal reversal of a natural number. -/
def rev (k : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 k).reverse

/-- One step: k ↦ (k+1) + rev(k+1). -/
def step (k : ℕ) : ℕ := (k + 1) + rev (k + 1)

/-- Base-10 palindrome predicate. -/
def IsPal (k : ℕ) : Prop := (Nat.digits 10 k).reverse = Nat.digits 10 k

/-- A225538: least m ≥ 1 with step^[m] n a palindrome, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] n) then Nat.find h else 0

end OMA.S_oeis_a225538

open OMA.S_oeis_a225538

namespace Investigation

theorem first_image : step 1895 = 8877 := by decide +kernel

theorem zero_iff_no_pal (n : ℕ) :
    a n = 0 ↔ ∀ m, 0 < m → ¬ IsPal (step^[m] n) := by
  classical
  unfold a
  split_ifs with h
  · obtain ⟨hm, hp⟩ := Nat.find_spec h
    constructor
    · intro he
      omega
    · intro hh
      exact False.elim (hh _ hm hp)
  · simp only [true_iff]
    intro m hm hp
    exact h ⟨m, hm, hp⟩

theorem conjecture_requires_infinite_orbit
    (h : ∀ n : ℕ, n ≤ 3983 →
      (a n = 0 ↔ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983)) :
    ∀ k : ℕ, ¬ IsPal (step^[k] 8877) := by
  have hz : a 1895 = 0 := (h 1895 (by omega)).2 (Or.inl rfl)
  intro k hp
  have hh := (zero_iff_no_pal 1895).1 hz (k+1) (by omega)
  apply hh
  simpa only [Function.iterate_succ_apply, first_image] using hp


def jump (u : ℕ) := u + rev u + 1

theorem shifted_step (n : ℕ) : step n + 1 = jump (n+1) := rfl

theorem shifted_iterate (k n : ℕ) : step^[k] n + 1 = jump^[k] (n+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', shifted_step, ih]

theorem step_gt (n : ℕ) : n < step n := by
  unfold step
  omega

theorem orbit_lower_bound (k n : ℕ) : n+k ≤ step^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := step_gt (step^[k] n)
    omega

#print axioms conjecture_requires_infinite_orbit
#print axioms shifted_iterate
#print axioms orbit_lower_bound

-- The existence of a carry alone is not an inductive invariant.
def CarryFree (n : ℕ) : Prop :=
  ∀ s ∈ (Nat.digits 10 n).zipWith (· + ·) (Nat.digits 10 n).reverse, s < 10

theorem carry_can_disappear : ¬ CarryFree 10501 ∧ CarryFree (jump 10501) := by
  unfold CarryFree
  decide +kernel


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem delayed_palindrome : IsPal (step^[84] 74999299) := by
  unfold IsPal
  decide +kernel


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem delayed_no_earlier : ∀ k : Fin 83, ¬ IsPal (step^[k.val+1] 74999299) := by
  unfold IsPal
  decide +kernel

#print axioms delayed_palindrome
#print axioms delayed_no_earlier

theorem delayed_value : a 74999299 = 84 := by
  classical
  have h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] 74999299) :=
    ⟨84, by omega, delayed_palindrome⟩
  rw [a, dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by omega, delayed_palindrome⟩, ?_⟩
  intro m hm hpal
  have hp := delayed_no_earlier ⟨m-1, by omega⟩
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hp
  exact hp hpal.2

theorem rev_mod_nine (n : ℕ) : rev n % 9 = n % 9 := by
  unfold rev
  rw [Nat.ofDigits_mod]
  norm_num only at *
  rw [Nat.ofDigits_one, List.sum_reverse]
  exact (Nat.modEq_nine_digits_sum n).symm

theorem step_mod_nine (n : ℕ) : (step n + 2) % 9 = (2 * (n+2)) % 9 := by
  have h := rev_mod_nine (n+1)
  unfold step
  omega

theorem orbit_mod_nine (k n : ℕ) :
    (step^[k] n + 2) % 9 = (2^k * (n+2)) % 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', step_mod_nine, Nat.mul_mod, ih]
    rw [← Nat.mul_mod, pow_succ]
    congr 1
    ring

#print axioms delayed_value
#print axioms orbit_mod_nine

def carryDigits : ℕ → List ℕ → List ℕ × ℕ
  | c, [] => ([], c)
  | c, s :: ss =>
    let t := carryDigits ((s+c)/10) ss
    ((s+c)%10 :: t.1, t.2)

def boundaryNext (s : List ℕ) (r : ℕ) : List ℕ :=
  let lo := (carryDigits 1 s).1
  let hi := carryDigits r s.reverse
  lo.zipWith (· + ·) (if hi.2 = 0 then hi.1.reverse else 1 :: hi.1.reverse)

def boundaryInitial : List ℕ := [6, 4, 18, 18, 7, 15, 10, 12, 10, 5, 4, 0, 2, 8, 6, 1, 1, 7, 8, 3, 6, 8, 9, 7]

def boundaryPath : List ℕ := [1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem boundaryInitial_eq : boundaryInitial =
    ((Nat.digits 10 (jump^[101] 8878)).zipWith (· + ·)
      (Nat.digits 10 (jump^[101] 8878)).reverse).take 24 := by
  decide +kernel

theorem boundaryPath_bits : ∀ r ∈ boundaryPath, r = 0 ∨ r = 1 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem boundaryPath_small :
    ∀ s ∈ boundaryPath.foldl boundaryNext boundaryInitial, s < 10 := by decide +kernel

theorem no_closed_boundary_invariant :
    ¬ ∃ I : Set (List ℕ), boundaryInitial ∈ I ∧
      (∀ s ∈ I, ∀ r, (r = 0 ∨ r = 1) → boundaryNext s r ∈ I) ∧
      (∀ s ∈ I, ∃ d ∈ s, 10 ≤ d) := by
  rintro ⟨I, hinit, hnext, hcarry⟩
  have closed : ∀ (rs : List ℕ), (∀ r ∈ rs, r = 0 ∨ r = 1) →
      ∀ s ∈ I, rs.foldl boundaryNext s ∈ I := by
    intro rs
    induction rs with
    | nil => intro _ s hs; exact hs
    | cons r rs ih =>
      intro hr s hs
      apply ih (fun b hb => hr b (by simp [hb]))
      exact hnext s hs r (hr r (by simp))
  obtain ⟨d, hd, hlarge⟩ := hcarry _ (closed boundaryPath boundaryPath_bits _ hinit)
  have hsmall := boundaryPath_small d hd
  omega

#print axioms boundaryInitial_eq
#print axioms no_closed_boundary_invariant


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem long_delayed_palindrome : IsPal (step^[119] 9444467000005) := by
  unfold IsPal
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem long_delayed_no_earlier : ∀ k : Fin 118, ¬ IsPal (step^[k.val+1] 9444467000005) := by
  unfold IsPal
  decide +kernel

theorem long_delayed_value : a 9444467000005 = 119 := by
  classical
  have h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] 9444467000005) :=
    ⟨119, by omega, long_delayed_palindrome⟩
  rw [a, dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by omega, long_delayed_palindrome⟩, ?_⟩
  intro m hm hpal
  have hp := long_delayed_no_earlier ⟨m-1, by omega⟩
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hp
  exact hp hpal.2

#print axioms long_delayed_value


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R1.H1.lean (via LTS Wiki)
def decimalDigits : ℕ → ℕ → List ℕ
  | 0, n => Nat.digits 10 n
  | k + 1, n => if n = 0 then [] else n % 10 :: decimalDigits k (n / 10)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R1.H1.lean (via LTS Wiki)
theorem decimalDigits_eq (k n : ℕ) : decimalDigits k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n = 0
    · simp [decimalDigits, h]
    · rw [decimalDigits, if_neg h, ih, ← Nat.digits_eq_cons_digits_div (by decide) h]

def prefixNonpal : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n =>
    let ds := decimalDigits 8192 n
    if ds.reverse == ds then false else
      prefixNonpal k (n+1+Nat.ofDigits 10 (decimalDigits 8192 (n+1)).reverse)

theorem prefixNonpal_sound (k n : ℕ) (h : prefixNonpal k n = true) :
    ∀ j < k, ¬ IsPal (step^[j] n) := by
  induction k generalizing n with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [prefixNonpal, decimalDigits_eq, beq_iff_eq] at h
    split_ifs at h with hp
    have ht : prefixNonpal k (step n) = true := h
    intro j hj
    cases j with
    | zero => simpa only [Function.iterate_zero_apply, IsPal] using hp
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact ih (step n) ht j (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_first_thousand : ∀ k < 1000, ¬ IsPal (step^[k] 8877) := by
  exact prefixNonpal_sound 1000 8877 (by decide +kernel)

#print axioms orbit_first_thousand


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_first_ten_thousand : ∀ k < 10000, ¬ IsPal (step^[k] 8877) := by
  exact prefixNonpal_sound 10000 8877 (by decide +kernel)

#print axioms orbit_first_ten_thousand
end Investigation
