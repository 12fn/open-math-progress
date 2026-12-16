import Base
import T

namespace Granvik
open OMA.S_oeis_a275345
open Polynomial
noncomputable section

lemma sig_degree (s : Multiset ℕ) : (sigPoly s).natDegree ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons e s ih =>
    unfold sigPoly at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ ih)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (natDegree_prod_le _ _).trans (by simp only [natDegree_X_add_C]; simp)

lemma sig_diff (s : Multiset ℕ) :
    (fwdDiff 1)^[s.sum+1] (sigPoly s).eval = 0 :=
  Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le (sig_degree s))

def numer (s : Multiset ℕ) := num s.sum (sigPoly s).eval 1
def specPoly (s : Multiset ℕ) := (1-X)^s.sum - X^2 * numer s

lemma numer_zero (s : Multiset ℕ) : (numer s).eval 0 = 1 := by
  rw [numer, num_zero]
  simpa [sigPolyVal_one] using sigPoly_eval_nat s (j := 1) le_rfl

lemma numer_ne (s : Multiset ℕ) : numer s ≠ 0 := by
  intro h
  have := numer_zero s
  simp [h] at this

lemma numer_degree {s : Multiset ℕ} {k : ℕ} (hk : k ∈ s) :
    k + (numer s).natDegree ≤ s.sum := by
  have h : ∀ i : ℕ, i < k → (sigPoly s).eval (-(i : ℚ)) = 0 := by
    intro i hi
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hk
    unfold sigPoly
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_mul, eval_prod,
        Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp), mul_zero, zero_mul]
  have hl := num_degree s.sum (sigPoly s).eval (1-k)
  rw [num_pow_shift _ _ (sig_diff s) k h] at hl
  change (X^k * numer s).natDegree ≤ s.sum at hl
  rw [
    natDegree_mul (pow_ne_zero _ X_ne_zero) (numer_ne s), natDegree_X_pow] at hl
  exact hl

lemma numer_injective {s t : Multiset ℕ} (hs : ∀ e ∈ s, 1 ≤ e)
    (ht : ∀ e ∈ t, 1 ≤ e) (hd : s.sum = t.sum) (he : numer s = numer t) : s = t := by
  apply signature_eq_of_sigPolyVal_eq hs ht
  rintro (_|j) hj
  · omega
  have ht' := sig_diff t
  unfold numer at he
  rw [← hd] at ht' he
  have h := num_injective (sig_diff s) ht' he j
  rw [add_comm, ← Nat.cast_succ, sigPoly_eval_nat s hj, sigPoly_eval_nat t hj] at h
  exact_mod_cast h

set_option maxHeartbeats 600000 in
lemma spec_root {s : Multiset ℕ} {u : ℝ} (hs : ∀ e ∈ s, 1 ≤ e) (hne : s ≠ 0)
    (hu : 0 < u) (hu' : u < 1) (hr : HR s u = 1) : aeval u (specPoly s) = 0 := by
  have h := (summable_sigPolyVal_norm s hu.le hu').hasSum
  rw [tsum_sigPolyVal_of_HR_eq_one hs hne hu hu' hr] at h
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, sigPolyVal_zero_of_ne_zero hs hne, Nat.cast_zero,
    zero_mul, sub_zero] at h'
  have hj : HasSum (fun j : ℕ => u * (((sigPoly s).eval (1+j) : ℚ) : ℝ) * u^j)
      (u * (1-u))⁻¹ := by
    refine h'.congr_fun fun j => ?_
    rw [add_comm (1 : ℚ), ← Nat.cast_succ, sigPoly_eval_nat _ (by omega), pow_succ]
    push_cast
    ring
  have ha := num_eval s.sum (sigPoly s).eval 1 (u := u) (w := u) (sig_diff s) hj
  have hne' : 1-u ≠ 0 := by linarith
  rw [pow_succ] at ha
  field_simp at ha
  simp only [specPoly, numer, map_sub, map_pow, map_one, aeval_X, map_mul]
  linear_combination -ha

end
end Granvik
