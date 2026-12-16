import Kswap
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma four_arith {E M N B : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hb : 0 < B)
    (h : E^2 ≤ M*(E+N^2)) : E ≤ 2*M+B*N+M*N/B := by
  by_contra! hh
  have h1 : 0 ≤ M*N/B := by positivity
  have h2 : 2*M < E := by linarith [mul_nonneg hb.le hN]
  have h3 : B*N+M*N/B < E := by linarith
  have h4 := pow_le_pow_left₀ (by positivity) h3.le 2
  have he : B*N*(M*N/B) = M*N^2 := by field_simp
  nlinarith only [h,h4,sq_nonneg (B*N-M*N/B),he,mul_lt_mul_of_pos_right h2
    (by linarith : 0 < E)]

lemma four_bound (A D : Finset ℕ) (f : ℕ → Finset ℕ)
    (hs : ∀ v ∈ A, f v ⊆ D)
    (hd : (A : Set ℕ).PairwiseDisjoint fun v => (f v).offDiag)
    {B : ℝ} (hb : 0 < B) :
    ∑ v ∈ A, ((f v).card:ℝ) ≤ 2*A.card+B*D.card+(A.card:ℝ)*D.card/B := by
  have hsub : (A.biUnion fun v => (f v).offDiag) ⊆ D ×ˢ D := by
    intro x hx
    obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hl,hr,_⟩ := mem_offDiag.mp hx
    exact mem_product.mpr ⟨hs v hv hl,hs v hv hr⟩
  have h1 := card_le_card hsub
  rw [card_biUnion hd,card_product] at h1
  have h2 := Nat.cast_le (α:=ℝ) |>.mpr h1
  rw [Nat.cast_sum,Nat.cast_mul] at h2
  have he (v : ℕ) : ((f v).card:ℝ)^2 =
      ((f v).card:ℝ) + ((f v).offDiag.card:ℝ) := by
    have hu : (f v).card ≤ (f v).card * (f v).card := by nlinarith
    rw [offDiag_card,Nat.cast_sub hu,Nat.cast_mul]
    ring
  have h3 := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun v => ((f v).card:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,he,sum_add_distrib] at h3
  apply four_arith (by positivity) (by positivity) hb
  rw [sq (D.card:ℝ)]
  exact h3.trans (mul_le_mul_of_nonneg_left (add_le_add_right h2 _) (by positivity))
#print axioms four_bound

end OMA.A277312
