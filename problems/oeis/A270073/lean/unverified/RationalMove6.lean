import RationalShift6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

def pairs (P : Finset ℕ) (N : ℕ) := Icc 1 N ×ˢ P
def good (P : Finset ℕ) (N : ℕ) := (pairs P N).filter (fun z => ¬z.2 ∣ z.1)

lemma pair_count (P : Finset ℕ) (N : ℕ) : (pairs P N).card=N*P.card := by
  simp [pairs]

lemma move {a : ℕ → ℝ} (ha : ∀ i, |a i|≤1) (N : ℕ)
    (hU : ∀ q∈P, q≤U) (V : ℕ) :
    (P.card:ℝ)*V*|total a N|≤
    |∑ z ∈ pairs P N, total (fun j => a (z.1+4*z.2*j)) V|+
    (P.card:ℝ)*V*(8*(U:ℝ)*V) := by
  let T := P ×ˢ Icc 1 V
  let b := fun z : ℕ × ℕ => total (fun i => a (i+4*z.1*z.2)) N
  have ht : T.card=P.card*V := by simp [T]
  have he : ∑ z ∈ pairs P N, total (fun j => a (z.1+4*z.2*j)) V=∑ z∈T,b z := by
    unfold pairs T b total
    rw [sum_product,sum_product,sum_comm]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
  have hh : |∑ z∈T,(total a N-b z)| ≤ (P.card:ℝ)*V*(8*(U:ℝ)*V) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_card_nsmul _ _ (8*(U:ℝ)*V) ?_)
    · rw [nsmul_eq_mul,ht,Nat.cast_mul]
    rintro ⟨q,j⟩ hz
    obtain ⟨hq,hj⟩ := mem_product.mp hz
    apply (diff_shift ha N (4*q*j)).trans
    push_cast
    have h := hU q hq
    have h' := (mem_Icc.mp hj).2
    rw [show (2:ℝ)*(4*q*j)=8*q*j by ring]
    gcongr
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,ht,Nat.cast_mul] at hh
  rw [he,← abs_of_nonneg (by positivity : 0≤(P.card:ℝ)*V),← abs_mul]
  rw [abs_of_nonneg (by positivity : 0≤(P.card:ℝ)*V)]
  linarith only [hh,abs_sub_abs_le_abs_sub ((P.card:ℝ)*V*total a N) (∑ z∈T,b z)]

end FourSquareRefinement.RationalSum
