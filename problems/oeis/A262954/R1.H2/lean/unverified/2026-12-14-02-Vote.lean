import Rates
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def N (m : ℕ) := 2*m+1

def term (m j : ℕ) (u : ℝ) := u^j * (1-u)^(N m-j) * (N m).choose j
def vote (m : ℕ) (u : ℝ) := 2*∑ j ∈ range (N m+1), if m<j then term m j u else 0

theorem swap (hj : j ≤ N m) (u : ℝ) : term m (N m-j) (1-u) = term m j u := by
  rw [term,term,Nat.sub_sub_self hj,Nat.choose_symm hj,sub_sub_cancel,mul_comm ((1-u)^_)]

theorem complementary (m : ℕ) (u : ℝ) : vote m u + vote m (1-u) = 2 := by
  rw [vote,vote,← mul_add,← sum_range_reflect
    (fun j => if m < j then term m j (1-u) else 0),← sum_add_distrib]
  have he (j) (hj : j ∈ range (N m+1)) : (if m<j then term m j u else 0) +
      (if m<N m+1-1-j then term m (N m+1-1-j) (1-u) else 0) = term m j u := by
    rw [Nat.add_sub_cancel,swap (Nat.le_of_lt_succ (mem_range.mp hj))]
    have he : m<N m-j ↔ ¬ m<j := by unfold N;omega
    simp only [he]
    by_cases h : m<j <;> simp [h]
  rw [sum_congr rfl he]
  unfold term
  rw [← add_pow,add_sub_cancel,one_pow,mul_one]

theorem tail_term (hu : 0 ≤ u) (ht : u ≤ 1/4) (hj : m<j) (hj' : j≤N m) :
    term m j u ≤ (3/16:ℝ)^m * (1/4) * (N m).choose j := by
  have hp : u*(1-u) ≤ 3/16 := by nlinarith
  have h₁ : u^2 ≤ 3/16 := by nlinarith
  let r := j-(m+1)
  have he : m=r+(N m-j) := by simp only [r,N] at *;omega
  have ha : j=r*2+(N m-j)+1 := by simp only [r,N] at *;omega
  unfold term
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht' := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h₁ r)
    (pow_le_pow_left₀ (mul_nonneg hu (by linarith : 0≤1-u)) hp (N m-j))
    (by have : 0≤1-u := by linarith
        positivity) (by positivity)
  rw [← pow_add,← he,← pow_mul,mul_pow,mul_comm 2 r,← mul_assoc,← pow_add] at ht'
  apply le_trans _ (mul_le_mul ht' ht hu (by positivity))
  rw [show u^j = u^(r*2+(N m-j))*u by rw [← pow_succ,← ha]]
  exact le_of_eq (by ring)

theorem vote_small (hu : 0≤u) (ht : u≤1/4) (m : ℕ) :
    0 ≤ vote m u ∧ vote m u ≤ 2*(3/4:ℝ)^m := by
  have h : 0≤1-u := by linarith
  constructor
  · unfold vote term
    positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (b := ∑ j ∈ range (N m+1), (3/16:ℝ)^m * (1/4) * (N m).choose j)
  · apply sum_le_sum
    intro j hj
    split
    · exact tail_term hu ht (by assumption) (Nat.le_of_lt_succ (mem_range.mp hj))
    · positivity
  rw [← mul_sum,← Nat.cast_sum,Nat.sum_range_choose]
  push_cast
  rw [N,pow_succ,pow_mul]
  have he : (3/16:ℝ)^m * 4^m = (3/4:ℝ)^m := by rw [← mul_pow];norm_num
  norm_num
  nlinarith [show (0:ℝ) ≤ (3/4:ℝ)^m by positivity]

end
end A262954.Majority
