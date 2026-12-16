import SeedCheck
import Convolve
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

theorem base_le (a x : ℕ) : (∑ i ∈ range 729, baseTerm a x i) ≤ seed x := by
  have h := List.all_eq_true.mp smallRows (a%70) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [smallRow, Bool.and_eq_true, decide_eq_true_eq, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range] at h
  have per (i : ℕ) : baseTerm a x i = baseTerm (a%70) x i := by
    have hp : (729*a+i)%210 = (729*(a%70)+i)%210 := by omega
    unfold baseTerm
    simp only [Nat.gcd_rec 210 (729*a+i), Nat.gcd_rec 210 (729*(a%70)+i), hp]
  simp_rw [per]
  have sm (u : ℕ) (hu : u ≤ 12) : (∑ i ∈ range 729, baseTerm (a%70) u i) ≤ seed u := by
    have s := of_decide_eq_true (List.all_eq_true.mp h.2 u (List.mem_range.mpr (by omega)))
    rwa [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at s
  by_cases small : x ≤ 12
  · exact sm _ small
  · have e (i : ℕ) : baseTerm (a%70) x i =
        baseTerm (a%70) 12 i + unitTerm (a%70) i * (x-12) := by
      unfold baseTerm unitTerm
      split <;> simp <;> omega
    simp_rw [e]
    rw [sum_add_distrib, ← sum_mul]
    have r := add_le_add (sm 12 le_rfl) (Nat.mul_le_mul_right (x-12) h.1)
    rw [show seed 12 = 1098 by rfl] at r
    rw [seed, if_pos (by omega : 12 ≤ x)]
    exact r

def extraDigit (c n : ℕ) := if Nat.gcd 210 n = 1 then (Nat.digits 3 n).sum - c else 0

def window (c b a : ℕ) := ∑ i ∈ range b, extraDigit c (b*a+i)

lemma window_base (c a : ℕ) : window c 729 a ≤ seed ((Nat.digits 3 a).sum + 12 - c) := by
  refine le_trans ?_ (base_le a _)
  unfold window
  apply sum_le_sum
  intro i hi
  have h := wt_block 6 a i (mem_range.mp hi)
  unfold wt at h
  rw [← pow_add] at h
  have dig : (Nat.digits 3 (729*a+i)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 i).sum :=
    (pow_right_strictMono₀ (by norm_num : (1:ℚ)<8/7)).injective h
  unfold extraDigit baseTerm
  rw [dig]
  split <;> omega

lemma window_next (c b a : ℕ) :
    window c (b*3) a = window c b (3*a) + window c b (3*a+1) + window c b (3*a+2) := by
  unfold window
  rw [show b*3=b+b+b by omega, sum_range_add, sum_range_add, add_mul, add_mul]
  congr 1
  · congr 1
    · apply sum_congr rfl; intro i _; ring_nf
    · apply sum_congr rfl; intro i _; ring_nf
  · apply sum_congr rfl; intro i _; ring_nf

theorem window_le (j c a : ℕ) :
    window c (3^(6+j)) a ≤ trinum j ((Nat.digits 3 a).sum + 2*(6+j) - c) := by
  induction j generalizing a with
  | zero => exact window_base c a
  | succ j ih =>
    rw [← add_assoc, pow_succ, window_next, trinum]
    have h (d : ℕ) (hd : d < 3) := ih (3*a+d)
    have h₀ := h 0 (by decide)
    have h₁ := h 1 (by decide)
    have h₂ := h 2 (by decide)
    rw [Nat.add_comm (3*a), digit_append a 0 (by decide), zero_add, zero_add] at h₀
    rw [show (Nat.digits 3 (3*a+1)).sum = 1+(Nat.digits 3 a).sum by
        rw [add_comm, digit_append a 1 (by decide)]] at h₁
    rw [show (Nat.digits 3 (3*a+2)).sum = 2+(Nat.digits 3 a).sum by
        rw [add_comm, digit_append a 2 (by decide)]] at h₂
    let v := (Nat.digits 3 a).sum
    rw [show v + 2*(6+j+1) - c = 2+v+2*(6+j)-c by omega,
        show 2+v+2*(6+j)-c-1 = 1+v+2*(6+j)-c by omega,
        show 2+v+2*(6+j)-c-2 = v+2*(6+j)-c by omega]
    dsimp [v]
    omega
