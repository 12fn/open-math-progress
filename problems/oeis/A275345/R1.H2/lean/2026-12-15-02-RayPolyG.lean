import RayPrime
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def realCount (s : Multiset ℕ) : ℝ[X] := (sigPoly s).map (algebraMap ℚ ℝ)

lemma realCount_val (s : Multiset ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (realCount s).eval (i:ℝ) = (sigPolyVal s i : ℝ) := by
  have he := eval_map_apply (p := sigPoly s) (algebraMap ℚ ℝ) (i:ℚ)
  rw [sigPoly_eval_nat _ hi] at he
  simpa [realCount] using he

lemma realCount_zero {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) (h0 : 0 < a) :
    (realCount s).eval 0 = 0 := by
  have hh : (sigPoly s).eval 0 = 0 := by
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [sigPoly,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_mul]
    have he : (∏ i ∈ Finset.range a, (X+C (i:ℚ))).eval 0 = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr h0) (by simp)
    rw [he,mul_zero,zero_mul]
  simpa [realCount,hh] using eval_map_apply (p := sigPoly s) (algebraMap ℚ ℝ) 0

lemma ray_proportion {s t : Multiset ℕ} {x y : ℝ} {k : ℕ}
    (h : ∀ N : ℕ, ∃ j ≥ N, (sigPolyVal s j:ℝ)*x = (sigPolyVal t (j+k):ℝ)*y) (z : ℝ) :
    (realCount s).eval z * x = (realCount t).eval (z+k) * y := by
  let P := realCount s * C x - (realCount t).comp (X + C (k:ℝ)) * C y
  have hz : P = 0 := by
    by_contra hn
    obtain ⟨M,hM⟩ := P.roots.toFinset.bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt M
    obtain ⟨j,hj,he⟩ := h (N+1)
    have hv : (j : ℝ) ∈ P.roots := by
      rw [mem_roots hn,IsRoot]
      unfold P
      rw [eval_sub,eval_mul,eval_C,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_C,
        ← Nat.cast_add,realCount_val _ (by omega), realCount_val _ (by omega),he,sub_self]
    exact (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ j))).not_ge
      (hM (Multiset.mem_toFinset.mpr hv))
  have hh := congrArg (eval z) hz
  simpa [P,sub_eq_zero] using hh

lemma ray_equal {s t : Multiset ℕ} {x y : ℝ}
    (hs : ∀ i ∈ s, 1 ≤ i) (ht : ∀ i ∈ t, 1 ≤ i) (hx : x ≠ 0)
    (h : ∀ N : ℕ, ∃ j ≥ N, (sigPolyVal s j:ℝ)*x = (sigPolyVal t j:ℝ)*y) : s=t := by
  have hi (j : ℕ) (hj : 1 ≤ j) : (sigPolyVal s j:ℝ)*x = (sigPolyVal t j:ℝ)*y := by
    have hv := ray_proportion (k := 0) h j
    rwa [Nat.cast_zero,add_zero,realCount_val _ hj,realCount_val _ hj] at hv
  have he : x=y := by simpa [sigPolyVal_one] using hi 1 le_rfl
  subst y
  exact signature_eq_of_sigPolyVal_eq hs ht (fun j hj => Nat.cast_injective (R := ℝ)
    (mul_right_cancel₀ hx (hi j hj)))

end
end Granvik
