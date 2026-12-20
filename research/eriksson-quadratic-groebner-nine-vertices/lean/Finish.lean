import Result
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.Ideal.Maps

noncomputable section
namespace Nine
open MvPolynomial

theorem finite_basis (T : Shape) (K : Type*) [Field K] :
    (basis T K).Finite := by
  have h : {u : E | u.degree ≤ 2}.Finite := Finsupp.finite_of_degree_le 2
  apply ((h.prod h).image (fun p : E × E => binom p.1 p.2 : E × E → MvPolynomial Word9 K)).subset
  rintro g ⟨u,v,rfl,hu,hv,_,_⟩
  refine ⟨(u,v), ?_, rfl⟩
  change u.degree ≤ 2 ∧ v.degree ≤ 2
  rw [Finsupp.card_toMultiset] at hu
  rw [Finsupp.card_toMultiset,Finsupp.card_toMultiset] at hv
  change u.degree = 1 ∨ u.degree = 2 at hu
  change v.degree = u.degree at hv
  omega

/-- Every reduced remainder in the kernel is zero. Apply Mathlib division
to deduce ideal generation from the leading-divisor property. -/
theorem generates (T : Shape) (K : Type*) [Field K] :
    Ideal.span (basis T K) = RingHom.ker (phi T (K:=K)) := by
  have gb := quadratic T K
  have sub : Ideal.span (basis T K) ≤ RingHom.ker (phi T (K:=K)) :=
    Ideal.span_le.mpr fun g hg => RingHom.mem_ker.mpr (gb.1 g hg).1
  refine le_antisymm sub ?_
  intro f hf
  have unit : ∀ b ∈ basis T K, IsUnit ((order T).leadingCoeff b) := by
    intro b hb
    rw [isUnit_iff_ne_zero, Ne, MonomialOrder.leadingCoeff_eq_zero_iff]
    exact (gb.1 b hb).2.1
  obtain ⟨q,r,eq,_,normal⟩ := MonomialOrder.div_set unit f
  have hs : f - r ∈ Ideal.span (basis T K) :=
    (Finsupp.mem_span_iff_linearCombination _ _ _).mpr ⟨q, (eq_sub_iff_add_eq.mpr eq.symm)⟩
  have hr : r ∈ RingHom.ker (phi T (K:=K)) := by
    simpa using (RingHom.ker (phi T (K:=K))).sub_mem hf (sub hs)
  have zero : r = 0 := by
    by_contra ne
    obtain ⟨g,hg,le⟩ := gb.2 r (RingHom.mem_ker.mp hr) ne
    exact normal _ (MonomialOrder.degree_mem_support ne) g hg le
  simpa [zero] using hs

theorem nine (T : Shape) (K : Type*) [Field K] :
    (basis T K).Finite ∧
    Ideal.span (basis T K) = RingHom.ker (phi T (K:=K)) ∧
    QuadraticGB T (order T) (basis T K) :=
  ⟨finite_basis T K, generates T K, quadratic T K⟩

#print axioms nine
end Nine
