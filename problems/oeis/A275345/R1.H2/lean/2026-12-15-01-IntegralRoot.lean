import IntSeries
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def padded (s : Multiset ℕ) (k : ℕ) (i : ℕ) : ℤ :=
  if i < k then 0 else counts s (i-k)

lemma padded_interp {s : Multiset ℕ} {k e : ℕ} (he : e ∈ s) (hk : k ≤ e) (i : ℕ) :
    (padded s k i : ℚ) = (sigPoly s).eval (1-(k : ℚ)+i) := by
  unfold padded
  split_ifs with hi
  · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem he
    rw [Int.cast_zero, sigPoly, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_mul,
      eval_prod, Finset.prod_eq_zero (Finset.mem_range.mpr (show k-i-1 < e by omega)) ?_,
      mul_zero, zero_mul]
    rw [eval_add, eval_X, eval_C, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [show 1 - (k : ℚ) + i = ((i-k+1 : ℕ) : ℚ) by
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]; ring,
        sigPoly_eval_nat s (by omega)]
    simp [counts]

lemma padded_gen {s : Multiset ℕ} {k e : ℕ} (he : e ∈ s) (hk : k ≤ e) :
    gen s.sum (padded s k) = X^k * gen s.sum (counts s) := by
  induction k with
  | zero => simp [show padded s 0 = counts s by ext i; simp [padded]]
  | succ k ih =>
    have ht : (fun i => padded s (k+1) (i+1)) = padded s k := by
      ext i
      simp [padded]
    rw [gen_tail _ _ (interp_diff (padded_interp he hk)), ht, ih (by omega),
        show padded s (k+1) 0 = 0 by simp [padded], map_zero, mul_zero, zero_add,
        pow_succ', mul_assoc]

lemma gen_const (s : Multiset ℕ) : (gen s.sum (counts s)).eval 0 = 1 := by
  have h (d : ℕ) : (gen d (counts s)).eval 0 = 1 := by
    cases d <;> simp [gen, counts, sigPolyVal_one]
  exact h _

lemma gen_short {s : Multiset ℕ} {e : ℕ} (he : e ∈ s) :
    e + (gen s.sum (counts s)).natDegree ≤ s.sum := by
  have h := gen_bound s.sum (padded s e)
  have hne : gen s.sum (counts s) ≠ 0 := by
    intro hz
    have := gen_const s
    simp [hz] at this
  rw [padded_gen he le_rfl, natDegree_mul (pow_ne_zero _ X_ne_zero) hne, natDegree_X_pow] at h
  exact h

lemma integral_reciprocal {s : Multiset ℕ} {e : ℕ} {u : ℝ}
    (he : e ∈ s) (he3 : 3 ≤ e) (hz : aeval u (radix s) = 0) : IsIntegral ℤ u := by
  let q : ℤ[X] := (-1)^s.sum * (X^2 * gen s.sum (counts s))
  have hlt : q.natDegree < ((X - C 1 : ℤ[X])^s.sum).natDegree := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hb := gen_short he
    unfold q
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow, natDegree_neg, natDegree_one, mul_zero, zero_add]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_pow]
    omega
  refine ⟨_, ((monic_X_sub_C (1 : ℤ)).pow s.sum).sub_of_left (degree_lt_degree hlt), ?_⟩
  change aeval u ((X-C 1 : ℤ[X])^s.sum - q) = 0
  rw [show (X-C 1 : ℤ[X])^s.sum - q = (-1)^s.sum * radix s by
        rw [radix, mul_sub, ← mul_pow, C_1]; simp [q], map_mul, hz, mul_zero]


lemma min_degree {u : ℝ} (hu : 0 < u) (hv : u < 1) (hi : IsIntegral ℤ u) :
    2 ≤ (minpoly ℤ u).natDegree := by
  have hp := minpoly.natDegree_pos hi
  by_contra! h
  obtain ⟨z, hz⟩ := minpoly.natDegree_eq_one_iff.mp
    (show (minpoly ℤ u).natDegree = 1 by omega)
  change (z : ℝ) = u at hz
  rw [← hz] at hu hv
  have h1 : 0 < z := by exact_mod_cast hu
  have h2 : z < 1 := by exact_mod_cast hv
  omega

lemma common_mod {s t : Multiset ℕ} {u : ℝ} (hu : 0 < u) (hv : u < 1)
    (hi : IsIntegral ℤ u) (hs : aeval u (radix s) = 0) (ht : aeval u (radix t) = 0)
    (p : ℕ) [Fact p.Prime] :
    ∃ q : (ZMod p)[X], q.Monic ∧ 2 ≤ q.natDegree ∧
      q ∣ (radix s).map (Int.castRingHom (ZMod p)) ∧
      q ∣ (radix t).map (Int.castRingHom (ZMod p)) := by
  let φ := Int.castRingHom (ZMod p)
  have hm := minpoly.monic hi
  exact ⟨_, hm.map φ, (hm.natDegree_map φ).symm ▸ min_degree hu hv hi,
    Polynomial.map_dvd φ (minpoly.isIntegrallyClosed_dvd hi hs),
    Polynomial.map_dvd φ (minpoly.isIntegrallyClosed_dvd hi ht)⟩

end
end Granvik
