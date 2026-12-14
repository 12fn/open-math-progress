import AutomorphismCounts
import Arithmetic

namespace OMA.S_oeis_a197988

noncomputable def classAutProfile (n : ℕ) (c : Classes (boundary n)) : ℕ×ℕ :=
  (Nat.card (RimDirectIsomorphism c.out.val c.out.val),
   Nat.card (RimReverseIsomorphism c.out.val c.out.val))

noncomputable def markedWeight (n : ℕ) (c : Classes (boundary n)) : ℕ :=
  6/((classAutProfile n c).1+(classAutProfile n c).2)

noncomputable def reflectionWeight (n : ℕ) (c : Classes (boundary n)) : ℕ :=
  2*(classAutProfile n c).2/((classAutProfile n c).1+(classAutProfile n c).2)

noncomputable def rotationWeight (n : ℕ) (c : Classes (boundary n)) : ℕ :=
  3*((classAutProfile n c).1-1)/((classAutProfile n c).1+(classAutProfile n c).2)

noncomputable def weightedMarkedTotal (n : ℕ) [Finite (Classes (boundary n))] : ℕ := by
  classical
  letI := Fintype.ofFinite (Classes (boundary n))
  exact ∑ c, markedWeight n c

noncomputable def weightedReflectionTotal (n : ℕ) [Finite (Classes (boundary n))] : ℕ := by
  classical
  letI := Fintype.ofFinite (Classes (boundary n))
  exact ∑ c, reflectionWeight n c

noncomputable def weightedRotationTotal (n : ℕ) [Finite (Classes (boundary n))] : ℕ := by
  classical
  letI := Fintype.ofFinite (Classes (boundary n))
  exact ∑ c, rotationWeight n c

lemma class_weight_balance {n : ℕ} (hn : 0<n) (c : Classes (boundary n)) :
    markedWeight n c+3*reflectionWeight n c+2*rotationWeight n c=6 := by
  exact automorphism_weight_balance hn c.out.property

lemma weighted_class_count {n : ℕ} (hn : 0<n) [Finite (Classes (boundary n))] :
    6*Nat.card (Classes (boundary n))=
      weightedMarkedTotal n+3*weightedReflectionTotal n+2*weightedRotationTotal n := by
  classical
  letI := Fintype.ofFinite (Classes (boundary n))
  have hs := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun c _ => class_weight_balance hn c)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
  simpa [weightedMarkedTotal,weightedReflectionTotal,weightedRotationTotal,
    Nat.card_eq_fintype_card,Nat.mul_comm] using hs.symm

lemma main_of_symmetry_sums
    (hfinite : ∀ n : ℕ, 0<n → Finite (Classes (boundary n)))
    (hm : ∀ n (hn : 0<n), letI := hfinite n hn; weightedMarkedTotal n=markedCount n)
    (hr : ∀ n (hn : 0<n), letI := hfinite n hn; weightedReflectionTotal n=reflectionCount n)
    (hz : ∀ n (hn : 0<n), letI := hfinite n hn; weightedRotationTotal n=n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
    series * ((1-PowerSeries.X)^4 * (1+PowerSeries.X)^2 * (1+PowerSeries.X+PowerSeries.X^2)) =
      (PowerSeries.X^7+PowerSeries.X^5+PowerSeries.X^4+2*PowerSeries.X^3+2*PowerSeries.X+1)*PowerSeries.X := by
  apply main_of_integer_counts
  intro n hn
  letI := hfinite n hn
  have hs := weighted_class_count hn
  rw [hm n hn,hr n hn,hz n hn] at hs
  exact hs

end OMA.S_oeis_a197988
