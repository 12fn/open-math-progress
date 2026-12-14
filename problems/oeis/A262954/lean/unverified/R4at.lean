import R4as
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}
open RedLog (pool mem_pool pool_sub)
open Straight (ps w)
open ArithmeticFunction

def sign12 (n : ℕ) := if 3 ∣ n then 0 else sign4 n

def walk12 (n : ℕ) : ℝ :=
  if n%12=0 ∨ n%12=11 then 0 else if n%12=5 ∨ n%12=6 then 2 else 1

theorem sign12_mul (n m : ℕ) : sign12 (n*m) = sign12 n * sign12 m := by
  simp only [sign12,Nat.prime_three.dvd_mul,sign4_mul]
  split_ifs <;> first | rfl | simp_all

theorem sign12_prime (hp : p ∈ pool 3 M) : sign12 p = -1 := by
  obtain ⟨ht,hm,_,hl⟩ := mem_pool.mp hp
  have he : ¬3 ∣ p := fun h => by
    rcases (Nat.dvd_prime ht).mp h with h'|h' <;> omega
  exact (if_neg he).trans (sign_red hm)

theorem sign12_prod (S : Finset ℕ) : sign12 (modulus S) = ∏ p ∈ S, sign12 p := by
  induction S using Finset.induction_on with
  | empty => norm_num [sign12,sign4,modulus]
  | @insert p S h ih =>
    rw [modulus,prod_insert h,sign12_mul,prod_insert h,← ih]
    rfl

theorem walk12_step (n : ℕ) : walk12 (n+1) = walk12 n + sign12 (n+1) := by
  unfold walk12 sign12 sign4
  simp only [Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> first | omega | norm_num

theorem walk12_sum (N : ℕ) : ∑ i ∈ Icc 1 N, sign12 i = walk12 N := by
  induction N with
  | zero => simp [walk12]
  | succ n ih => rw [sum_Icc_succ_top (by omega),ih,walk12_step]

theorem walk12_nn (n : ℕ) : 0 ≤ walk12 n := by
  unfold walk12
  split_ifs <;> norm_num

theorem walk12_ge (hp : 0 < n) (hn : n < 11) : 1 ≤ walk12 n := by
  rw [walk12,Nat.mod_eq_of_lt (by omega : n < 12)]
  split_ifs <;> first | omega | norm_num


def count6 (n : ℕ) := 2*(n/6) + if n%6=0 then 0 else if n%6=5 then 2 else 1

theorem count6_step (n : ℕ) :
    count6 (n+1) = count6 n + if (n+1)%6=1 ∨ (n+1)%6=5 then 1 else 0 := by
  unfold count6
  split_ifs <;> omega

theorem sign12_abs (n : ℕ) :
    |sign12 n| = if n%6=1 ∨ n%6=5 then 1 else 0 := by
  simp only [sign12,sign4,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> first | omega | norm_num

theorem sign12_count (X : ℕ) : ∑ n ∈ Icc 1 X, |sign12 n| = (count6 X:ℝ) := by
  induction X with
  | zero => simp [count6]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,count6_step,sign12_abs]
    split <;> push_cast <;> rfl

theorem count6_le (X : ℕ) : (count6 X:ℝ) ≤ ((X:ℝ)+2)/3 := by
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast (show count6 X * 3 ≤ X+2 by unfold count6; split_ifs <;> omega)

end
end Uniform


end A262954
