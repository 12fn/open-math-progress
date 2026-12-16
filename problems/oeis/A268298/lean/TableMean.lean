import TableBlock
open Finset OMA.S_oeis_a268298
namespace A268298

lemma avoidsBlock_mul (p x y : ℕ) :
    avoidsBlock p (x*y) = avoidsBlock p x * avoidsBlock p y := by
  simp only [avoidsBlock,Nat.coprime_mul_iff_right]
  split_ifs <;> first | rfl | norm_num <;> tauto

lemma tableMod_pair {S : Finset ℕ} {B : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hd : tableMod S ∣ B) :
    ∑ z ∈ range B ×ˢ range B, ∏ p ∈ S, avoidsBlock p (z.1*z.2) =
      (B:ℝ)^2*∏ p ∈ S, (1-1/(p:ℝ))^2 := by
  rw [sum_product]
  simp_rw [avoidsBlock_mul,prod_mul_distrib,← mul_sum,← sum_mul]
  rw [tableMod_mean hs hd,← sq,mul_pow,prod_pow]

def tableWeight (S : Finset ℕ) (c : ℝ) (n : ℕ) :=
  ∏ p ∈ S, ((1-c)*avoidsBlock p n+c)

lemma tableWeight_mean {α : Type*} {S : Finset ℕ} {U : Finset α}
    (f : α → ℕ) (c L : ℝ) (g : ℕ → ℝ)
    (h : ∀ T ⊆ S, ∑ i ∈ U, ∏ p ∈ T, avoidsBlock p (f i) = L*∏ p ∈ T, g p) :
    ∑ i ∈ U, tableWeight S c (f i) = L*∏ p ∈ S, ((1-c)*g p+c) := by
  simp only [tableWeight,prod_add,prod_mul_distrib]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul,← mul_sum,h T (mem_powerset.mp hT)]
  ring

lemma tableWeight_pos (S : Finset ℕ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    0 < tableWeight S c n := by
  apply prod_pos
  intro i _
  rw [avoidsBlock]
  split <;> linarith

lemma tableWeight_inv (S : Finset ℕ) {c : ℝ} (n : ℕ) :
    (tableWeight S c n)⁻¹ = tableWeight S c⁻¹ n := by
  rw [tableWeight,← prod_inv_distrib,tableWeight]
  apply prod_congr rfl
  intro i _
  rw [avoidsBlock]
  split
  · rw [mul_one,mul_one,sub_add_cancel,sub_add_cancel,inv_one]
  simp
#print axioms tableMod_pair
#print axioms tableWeight_mean
