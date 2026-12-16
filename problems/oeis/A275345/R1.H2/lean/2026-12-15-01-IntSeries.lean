import Base
namespace Granvik
open Polynomial
noncomputable section

def counts (s : Multiset ℕ) (i : ℕ) : ℤ := sigPolyVal s (i+1)

def gen : ℕ → (ℕ → ℤ) → ℤ[X]
  | 0, f => C (f 0)
  | d+1, f => (1-X)^(d+1) * C (f 0) + X * gen d (fwdDiff 1 f)

lemma gen_bound (d : ℕ) (f : ℕ → ℤ) : (gen d f).natDegree ≤ d := by
  induction d generalizing f with
  | zero => simp [gen]
  | succ d ih =>
    rw [gen]
    apply natDegree_add_le_of_degree_le
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_pow, natDegree_C, add_zero]
      exact (Nat.mul_le_mul_left _ (natDegree_sub_le 1 (X : ℤ[X]) |>.trans
        (by simp : max (1 : ℤ[X]).natDegree X.natDegree ≤ 1))).trans (by simp)
    · exact natDegree_mul_le.trans (by rw [natDegree_X, add_comm]; exact Nat.succ_le_succ (ih _))

lemma count_degree (s : Multiset ℕ) : (sigPoly s).natDegree ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons a s ih =>
    simp only [sigPoly, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at *
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans ?_) ih)
    rw [natDegree_C, zero_add]
    apply (natDegree_prod_le _ _).trans
    simp only [natDegree_X_add_C]; simp

lemma interp_diff {s : Multiset ℕ} {f : ℕ → ℤ} {a : ℚ}
    (h : ∀ i : ℕ, (f i : ℚ) = (sigPoly s).eval (a+i)) :
    (fwdDiff 1)^[s.sum+1] f = 0 := by
  have step (k i : ℕ) : (((fwdDiff 1)^[k] f i : ℤ) : ℚ) =
      (fwdDiff 1)^[k] (sigPoly s).eval (a+i) := by
    induction k generalizing i with
    | zero => exact h i
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [fwdDiff, Int.cast_sub, ih, Nat.cast_add, Nat.cast_one, add_assoc]
  ext i
  have hi := step (s.sum+1) i
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le (count_degree s))] at hi
  simpa using hi

lemma counts_diff (s : Multiset ℕ) : (fwdDiff 1)^[s.sum+1] (counts s) = 0 := by
  refine interp_diff (a := 1) fun i => ?_
  rw [add_comm, ← Nat.cast_succ, sigPoly_eval_nat s (by omega)]
  simp [counts]


lemma gen_tail (d : ℕ) (f : ℕ → ℤ) (hf : (fwdDiff 1)^[d+1] f = 0) :
    gen d f = (1-X)^(d+1) * C (f 0) + X * gen d (fun i => f (i+1)) := by
  induction d generalizing f with
  | zero =>
    have ha : f 1 - f 0 = 0 := congrFun hf 0
    simp only [gen, zero_add, sub_eq_zero.mp ha]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hf
    simp only [gen]
    rw [ih _ hf]
    unfold fwdDiff
    simp only [zero_add, map_sub]
    ring

lemma gen_sum {d : ℕ} {f : ℕ → ℤ} {u w z : ℝ}
    (hf : (fwdDiff 1)^[d+1] f = 0)
    (hs : HasSum (fun i : ℕ => w * (f i : ℝ) * u^i) z) :
    w * aeval u (gen d f) = (1-u)^(d+1) * z := by
  induction d generalizing f w z <;> have tail : HasSum (fun i : ℕ => (w*u) * ((fwdDiff 1 f i : ℤ) : ℝ) * u^i)
      (z - w * (f 0 : ℝ) - u*z) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hs).sub (hs.mul_left u)
    simp only [Finset.sum_range_one, pow_zero, mul_one] at h
    refine h.congr_fun fun i => ?_
    simp only [fwdDiff, Int.cast_sub, pow_succ]
    ring
  case zero =>
    change fwdDiff 1 f = 0 at hf
    simp only [hf, Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul] at tail
    have ht := tail.unique hasSum_zero
    simp [gen]
    linarith
  case succ d ih =>
    rw [Function.iterate_succ_apply] at hf
    have h := ih hf tail
    simp only [gen, map_add, map_mul, map_pow, map_sub, map_one, aeval_X, aeval_C,
      algebraMap_int_eq, Int.coe_castRingHom]
    linear_combination h


def radix (s : Multiset ℕ) : ℤ[X] := (1-X)^s.sum - X^2 * gen s.sum (counts s)

lemma radix_eval {s : Multiset ℕ} {u : ℝ} (hp : ∀ e ∈ s, 1 ≤ e) (hn : s ≠ 0)
    (hu : 0 < u) (hv : u < 1) (he : HR s u = 1) : aeval u (radix s) = 0 := by
  have h := (summable_sigPolyVal_norm s hu.le hv).hasSum
  rw [tsum_sigPolyVal_of_HR_eq_one hp hn hu hv he] at h
  have ht := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, sigPolyVal_zero_of_ne_zero hp hn, Nat.cast_zero,
    zero_mul, sub_zero] at ht
  have hs : HasSum (fun i : ℕ => u * (counts s i : ℝ) * u^i) (u * (1-u))⁻¹ := by
    refine ht.congr_fun fun i => ?_
    simp [counts, pow_succ]
    ring
  have hh := gen_sum (counts_diff s) hs
  rw [pow_succ] at hh
  have : 1-u ≠ 0 := by linarith
  field_simp at hh
  simp only [radix, map_sub, map_pow, map_one, aeval_X, map_mul]
  linear_combination -hh

end
end Granvik
