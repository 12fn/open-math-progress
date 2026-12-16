import ACpacked
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def abovePrimes (X B : ℕ) := (Nat.primesLE X).filter fun q => B < q

lemma abovePrimes_spec {X B q : ℕ} :
    q ∈ abovePrimes X B ↔ q ≤ X ∧ q.Prime ∧ B < q := by
  simp only [abovePrimes,mem_filter,Nat.mem_primesLE,and_assoc]

lemma abovePrimes_sum (X : ℕ) {B : ℕ} (hb : 0 < B) :
    ∑ q ∈ abovePrimes X B, 1 / ((q:ℝ) * ↑(q-1:ℕ)) ≤ 1 / (B:ℝ) := by
  let f (q : ℕ) : ℝ := -(1 / ↑(q-1:ℕ))
  have hs : abovePrimes X B ⊆ Ico (B+1) (X+B+1) := by
    intro q hq
    obtain ⟨h,_,h'⟩ := abovePrimes_spec.mp hq
    exact mem_Ico.mpr ⟨h',by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  have he (q : ℕ) (hq : q ∈ Ico (B+1) (X+B+1)) :
      1 / ((q:ℝ) * ↑(q-1:ℕ)) = f (q+1) - f q := by
    have h := (mem_Ico.mp hq).1
    have h1 : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have h2 : 0 < (q:ℝ)-1 := by linarith
    simp only [f,Nat.add_sub_cancel,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    field_simp
    ring
  rw [sum_congr rfl he,sum_Ico_sub f (by omega)]
  simp only [f,Nat.add_sub_cancel,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

lemma divisiblePart_mass (X : ℕ) {q : ℕ} (hq : 0 < q) :
    mass (divisiblePart X q) ≤ mass (Icc 1 X) / q := by
  rw [←mass_scaling _ hq]
  apply mass_mono
  intro a ha
  obtain ⟨ha,⟨b,rfl⟩⟩ := mem_filter.mp ha
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  exact mem_image.mpr ⟨b,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left ..) h1,
    (Nat.le_mul_of_pos_left _ hq).trans h2⟩,rfl⟩
#print axioms abovePrimes_sum

end OMA.A277312
