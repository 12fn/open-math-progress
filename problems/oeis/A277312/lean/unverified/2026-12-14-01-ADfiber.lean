import ADtotal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def costFiber (X r : ℕ) := (cyclicInputs X).filter fun k => r ∈ (joint k).primeFactors

lemma costFiber_subset (X r : ℕ) :
    costFiber X r ⊆ divisiblePart X r ∪ (apPrimes X r).biUnion (divisiblePart X) := by
  intro k hk
  obtain ⟨hk,hr⟩ := mem_filter.mp hk
  obtain ⟨h,hc⟩ := cyclic_mem.mp hk
  rw [joint_factors h.1] at hr
  rcases mem_union.mp hr with hr|hr
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr h,Nat.dvd_of_mem_primeFactors hr⟩)
  obtain ⟨s,hs,hrs,hd⟩ := lam_parent hc.sq hr
  have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
  obtain ⟨hp,hsk,_⟩ := Nat.mem_primeFactors.mp hs
  rw [lam_prime hp (by omega)] at hd
  have hsX := (Nat.le_of_dvd h.1 hsk).trans h.2
  exact mem_union_right _ (mem_biUnion.mpr ⟨s,
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hsX,hp⟩,hd⟩,
    mem_filter.mpr ⟨mem_Icc.mpr h,hsk⟩⟩)

lemma costFiber_mass {r X : ℕ} (hr : r.Prime) :
    mass (costFiber X r) ≤ mass (Icc 1 X) * (1 / (r:ℝ) + mass (apPrimes X r)) := by
  refine (mass_mono (costFiber_subset X r)).trans ((mass_union_le _ _).trans ?_)
  rw [mul_add,←mul_div_assoc,mul_one]
  refine add_le_add (divisiblePart_mass X hr.pos) ((mass_biUnion_le _ _).trans ?_)
  rw [show mass (apPrimes X r) = ∑ s ∈ apPrimes X r, 1 / (s:ℝ) from rfl,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [←mul_div_assoc,mul_one]
  exact divisiblePart_mass X (Nat.mem_primesLE.mp (mem_filter.mp hs).1).2.pos

lemma costFiber_uniform {r X : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) (hr : r.Prime) :
    mass (costFiber X r) ≤ mass (Icc 1 X) * (1 + 2*A) * (1 / (r:ℝ)) := by
  have hu : mass (apPrimes X r) ≤ A / (r.totient:ℝ) := h r hr.pos (Nat.coprime_one_right _)
  rw [Nat.totient_prime hr] at hu
  have hr2 := hr.two_le
  have hr1 : 0 < r-1 := by omega
  have h2 : A / ↑(r-1:ℕ) ≤ 2*A/(r:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (r:ℝ) ≤ 2 * ↑(r-1:ℕ) := by exact_mod_cast (show r ≤ 2*(r-1) by omega)
    linarith only [mul_le_mul_of_nonneg_left hh ha]
  exact (costFiber_mass hr).trans ((mul_le_mul_of_nonneg_left
    (add_le_add_right (hu.trans h2) _) (mass_nonneg _)).trans_eq (by ring))
#print axioms costFiber_uniform

end OMA.A277312
