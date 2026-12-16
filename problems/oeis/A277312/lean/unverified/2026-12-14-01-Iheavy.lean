import Ilight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def shiftTail (f : ℕ → ℝ) (R Y : ℕ) : Finset ℕ :=
  (Icc 1 (Y / levelR R ^ 1000)).filter fun m =>
    Squarefree m ∧ drift R f + 10 * Real.log R < ∑ p ∈ m.primeFactors, f p

lemma shiftTail_mass {R Y : ℕ} (hr : 1 ≤ R) (hY : Y ≤ sizeR R)
    (hl : 1 ≤ Real.log (sizeR R)) (f : ℕ → ℝ) :
    (∑ m ∈ shiftTail f R Y, (m:ℝ)⁻¹) ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  let X := sizeR R
  let g := fun p : ℕ => Real.exp (f p) / p
  have hx : 2 ≤ X := by
    apply le_trans (level_ge R)
    exact Nat.le_self_pow (by unfold exponentR; omega) _
  have hm : ∀ m ∈ shiftTail f R Y, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE X := by
    intro m hm
    have hu := ((mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self ..)).trans hY
    exact ⟨(mem_filter.mp hm).2.1,fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hu,Nat.prime_of_mem_primeFactors hp⟩⟩
  have hg (p : ℕ) : 0 ≤ g p := by unfold g; positivity
  have hb := (subset_weight hm g hg).trans (weight_prod hx g hg)
  have h : Real.exp (drift R f + 10 * Real.log R) *
      (∑ m ∈ shiftTail f R Y, (m:ℝ)⁻¹) ≤ Real.exp (drift R f) * (Real.exp 4 * (1+Real.log X)) := by
    refine le_trans ?_ hb
    rw [mul_sum]
    apply sum_le_sum
    intro m h
    unfold g
    rw [shifted_prod (hm m h).1 f,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mem_filter.mp h).2.2.le) (by positivity)
  have hlog : Real.exp (10 * Real.log R) = (R:ℝ)^10 := by
    simpa using (Real.exp_nat_mul (Real.log R) 10).trans
      (congrArg (fun x : ℝ => x^10) (Real.exp_log (by positivity : 0 < (R:ℝ))))
  rw [Real.exp_add,hlog,mul_assoc] at h
  have h' := le_of_mul_le_mul_left h (Real.exp_pos _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine h'.trans ?_
  rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change 1 ≤ Real.log X at hl
  change 1 + Real.log X ≤ Real.exp 1 * Real.log X
  nlinarith [Real.exp_one_gt_d9]


lemma shiftTail_light (f : ℕ → ℕ → ℝ) :
    Light fun R Y => (shiftTail (f R) R Y).biUnion (shiftSift Y (levelR R)) := by
  refine shift_light (A:=fun R Y => shiftTail (f R) R Y) (fun _ _ _ h => (mem_filter.mp h).1)
    saving_ten ?_
  filter_upwards [log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with R hx hr Y hy
  exact shiftTail_mass hr hy hx (f R)

def shiftFactors (V p : ℕ) := ((p-1).primeFactors).filter (· ≤ V)
def shiftPart (V p : ℕ) := ∏ l ∈ shiftFactors V p, l

lemma shift_dvd (V p : ℕ) : shiftPart V p ∣ p-1 :=
  (prod_dvd_prod_of_subset (shiftFactors V p) (p-1).primeFactors id
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)

lemma shift_primes (V p : ℕ) : (shiftPart V p).primeFactors = shiftFactors V p :=
  Nat.primeFactors_prod fun l hl => Nat.prime_of_mem_primeFactors (mem_filter.mp hl).1

lemma shift_sq (V p : ℕ) : Squarefree (shiftPart V p) := by
  apply (squarefree_primorial V).squarefree_of_dvd
  refine prod_dvd_prod_of_subset (shiftFactors V p) (Nat.primesLE V) id ?_
  intro l hl
  obtain ⟨h,hle⟩ := mem_filter.mp hl
  exact Nat.mem_primesLE.mpr ⟨hle,Nat.prime_of_mem_primeFactors h⟩
#print axioms shift_sq

end OMA.A277312
