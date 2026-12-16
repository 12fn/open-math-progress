import ACgrow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma smallRetained_est (B : ℕ) :
    ∀ᶠ R : ℕ in atTop,
      (B:ℝ)*mass (smallRetained (sizeR R) (R^3) B) ≤ Real.log (sizeR R) := by
  let Q := Nat.primesLE B
  let A := ((Q.card:ℝ)+1)*B
  have hg : ∀ᶠ R : ℕ in atTop, ∀ q ∈ Q,
      3*A ≤ mass (blockers (sizeR R) (R^3) q) :=
    (eventually_all_finset Q).mpr fun q hq => blockers_grow (Nat.mem_primesLE.mp hq).2 _
  filter_upwards [hg,size_tendsto.eventually (eventually_ge_atTop 1),
    log_size_top.eventually (eventually_ge_atTop 1)] with R h hx hl
  let X := sizeR R
  let F (q : ℕ) := clearOf X (blockers X (R^3) q)
  have hu (q : ℕ) (hq : q ∈ Q) : A * mass (F q) ≤ Real.log X := by
    have hh := clearOf_upper hx (blockers_subset X (R^3) q)
    have he := mul_le_mul_of_nonneg_left (h q hq) (mass_nonneg (F q))
    linarith only [hh,he,hl]
  have h1 := (mul_le_mul_of_nonneg_left (mass_biUnion_le Q F)
    (show 0 ≤ A by unfold A; positivity))
  rw [mul_sum] at h1
  have h2 := h1.trans (sum_le_sum hu)
  rw [sum_const,nsmul_eq_mul] at h2
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<Q.card+1 by positivity)
  rw [←mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (log_nat_nonneg _))
#print axioms smallRetained_est

end OMA.A277312
