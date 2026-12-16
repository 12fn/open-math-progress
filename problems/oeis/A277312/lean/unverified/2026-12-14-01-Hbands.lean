import Htail
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma logShare_nn (l : ℕ) : 0 ≤ logShare l :=
  div_nonneg (log_nat_nonneg l) (by positivity)

lemma part_sum {S : Finset ℕ} {N : ℕ} (hs : ∀ l ∈ S, l.Prime) (hn : ∀ l ∈ S, l ≤ N)
    {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) :
    ∑ l ∈ S, f l ≤ ∑ l ∈ Nat.primesLE N, f l :=
  sum_le_sum_of_subset_of_nonneg (fun l hl => Nat.mem_primesLE.mpr ⟨hn l hl,hs l hl⟩)
    (fun l _ _ => hf l)

noncomputable def mainPrice (X l : ℕ) := Real.log l * mass (apPrimes X l)
noncomputable def totalShare (Q : ℕ) := ∑ l ∈ Nat.primesLE Q, logShare l
noncomputable def radLog (R m : ℕ) := ∑ l ∈ m.primeFactors with l ≤ R^10, Real.log l

lemma small_price {X R Q : ℕ} (hX : 1 ≤ Real.log X) (hq : Q ≤ R)
    (hQ : (Q:ℝ)*Real.log R^2 ≤ R) (hr : 1 ≤ Real.log R) :
    ∑ l ∈ Nat.primesLE Q, mainPrice X l ≤
      Real.log (Real.log X) * totalShare Q + 4*R := by
  have hx : 0 < Real.log R := by linarith
  have hcard : (Nat.primesLE Q).card ≤ Q := by
    have hs : Nat.primesLE Q ⊆ Icc 1 Q := fun l hl =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hl).2.pos,(Nat.mem_primesLE.mp hl).1⟩
    simpa using card_le_card hs
  refine le_trans (b:=∑ l ∈ Nat.primesLE Q,
    (Real.log (Real.log X) * logShare l + 4 * Real.log R^2)) ?_ ?_
  · apply sum_le_sum
    intro l hl
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hl
    have h0 := hp.pos
    have hu := Real.log_le_log (by positivity : 0 < (l:ℝ)) (Nat.cast_le.mpr (hle.trans hq))
    have ht := mul_le_mul_of_nonneg_left (ap_refined hp hX) (log_nat_nonneg l)
    unfold mainPrice logShare
    simp only [div_eq_mul_inv] at ht ⊢
    nlinarith [log_nat_nonneg l]
  · rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    apply add_le_add_right
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hcard) (sq_nonneg (Real.log R))]

lemma mid_price {X Q T : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) (hq : Q ≤ T) :
    ∑ l ∈ Nat.primesLE T, mainPrice X l ≤ ∑ l ∈ Nat.primesLE Q, mainPrice X l +
      A * (totalShare T - totalShare Q) := by
  have hs : Nat.primesLE Q ⊆ Nat.primesLE T := by
    intro l hl
    obtain ⟨he,hp⟩ := Nat.mem_primesLE.mp hl
    exact Nat.mem_primesLE.mpr ⟨he.trans hq,hp⟩
  rw [totalShare,totalShare,← sum_sdiff_eq_sub hs,mul_sum,add_comm,← sub_le_iff_le_add,
    ← sum_sdiff_eq_sub hs]
  refine sum_le_sum fun l hl => ?_
  have hp := (Nat.mem_primesLE.mp (mem_sdiff.mp hl).1).2
  have hh := h l hp.pos (Nat.coprime_one_right _)
  rw [Nat.totient_prime hp] at hh
  rw [mainPrice,logShare,← mul_div_assoc,mul_comm A (Real.log l),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (log_nat_nonneg l)
#print axioms mid_price

end OMA.A277312
