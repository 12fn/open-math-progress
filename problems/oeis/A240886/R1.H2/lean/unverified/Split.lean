import Progression
import Base
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

def digitExtra (u i : ℕ) := (Nat.digits 3 i).sum - u

theorem sum_rect {R : Type*} [AddCommMonoid R] (b M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b*M), f i = ∑ a ∈ range M, ∑ j ∈ range b, f (b*a+j) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem digit_sep (k a j : ℕ) (hj : j < 3^k) :
    (Nat.digits 3 (3^k*a+j)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 j).sum := by
  have h := wt_block k a j hj
  unfold wt at h
  rw [← pow_add] at h
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<8/7)).injective h

theorem sep_core {n k M : ℕ} (hn : n ≤ 3^k*M) (u v : ℕ) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card * (u+v)
      + (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra u a)
      + (∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j) := by
  let e (i : ℕ) := (Nat.digits 3 i).sum - (u+v)
  let ps (m : ℕ) := (range m).filter Nat.Prime
  have h₁ : digitSumPrimesBelow n ≤ (ps n).card * (u+v) + ∑ i ∈ ps (3^k*M), e i := by
    calc
      _ ≤ ∑ i ∈ ps n, (u+v + e i) := sum_le_sum fun i _ => by dsimp [e]; omega
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
        exact Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset_filter _ (range_mono hn))) _
  rw [add_assoc]
  refine h₁.trans (Nat.add_le_add_left ?_ _)
  have row (a : ℕ) : pcAP (3^k*a) 1 (3^k) * digitExtra u a =
      ∑ j ∈ range (3^k), if (3^k*a+j).Prime then digitExtra u a else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    simp [pcAP]
  have col (j : ℕ) : pcAP j (3^k) M * digitExtra v j =
      ∑ a ∈ range M, if (3^k*a+j).Prime then digitExtra v j else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    simp [pcAP, add_comm j]
  unfold ps
  rw [sum_filter, sum_rect]
  simp_rw [row, col]
  rw [sum_comm (s := range (3^k)) (t := range M), ← sum_add_distrib]
  refine sum_le_sum ?_
  intro a _
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro j hj
  unfold e digitExtra
  rw [digit_sep k a j (mem_range.mp hj)]
  split <;> omega

theorem row_bound {k : ℕ} (hk : 150 ≤ k) (hk' : k ≤ 500) (a : ℕ) :
    (pcAP (3^k*a) 1 (3^k):ℝ)*k ≤ 2.01*(3:ℝ)^k := by
  have h := progression_estimate (D := 2) (3^k*a) (q := 1) le_rfl (by norm_num)
    hk hk' (N := 3^k) (Nat.pow_le_pow_right (by decide) (by omega))
  push_cast at h
  linarith only [h]

theorem col_bound {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 500)
    (hm : 3^(h-1) ≤ M) (j : ℕ) :
    (pcAP j (3^k) M:ℝ)*h ≤ 3.01*(M:ℝ) := by
  have e : (3:ℝ) * ((Nat.totient (3^k):ℝ)/(3^k:ℕ)) = 2 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
    norm_num [pow_succ]
    field_simp
    <;> ring
  have H := progression_estimate (D := 3) j (q := 3^k) (show 0 < 3^k by positivity) e hh hh' hm
  linarith only [H]

