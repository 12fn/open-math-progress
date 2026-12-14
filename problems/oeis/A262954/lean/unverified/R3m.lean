import R3l
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

variable {S T : Finset ℕ} {f : ℕ → ℝ} {p N : ℕ}
variable {d e : Finset ℕ} {n : ℕ}

def U (N : ℕ) : ℝ := 3.5*Real.log N
def W (N : ℕ) : Weight := ramp (U N)
def K (N : ℕ) := U N^2 * Real.exp (2*U N) * B N ^ 20

theorem U_nn (hn : 0 < N) : 0 ≤ U N :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))

theorem K_nn (N : ℕ) : 0 ≤ K N := by unfold K; positivity

theorem W_nonneg (N : ℕ) (s : Finset ℕ) : 0 ≤ W N s := le_max_right ..

theorem W_le (hn : 0 < N) (hd : d ∈ (primes N).powerset) : W N d ≤ U N :=
  max_le (sub_le_self _ (hpos hd)) (U_nn hn)

theorem W_zero (hd : U N < height d) : W N d = 0 := max_eq_right (by linarith)

theorem W_cost (hn : 0 < N) : cost (primes N) (W N)^2 ≤ K N :=
  cost_square (Subset.refl (primes N)) (U_nn hn)
    (fun _ hd => by rw [abs_of_nonneg (W_nonneg ..)]; exact W_le hn hd) (fun _ _ => W_zero)

theorem diffW_le (hp : p ∈ primes N) (hd : d ∈ ((primes N).erase p).powerset) :
    0 ≤ diffW p (W N) d ∧ diffW p (W N) d ≤ Real.log p := by
  have ha : p ∉ d := fun h => notMem_erase p _ (mem_powerset.mp hd h)
  have hb : height (insert p d) = Real.log p + height d := sum_insert ha
  have ht := log_nn hp
  unfold diffW W ramp
  rw [hb]
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (U N - (Real.log p + height d)) 0])
      (add_nonneg ht (le_max_right ..))

theorem diffW_cost (hn : 0 < N) (hp : p ∈ primes N) :
    cost ((primes N).erase p) (diffW p (W N)) ^ 2 ≤ K N := by
  apply cost_square (erase_subset ..) (U_nn hn)
  · intro d hd
    rw [abs_of_nonneg (diffW_le hp hd).1,diffW]
    exact le_trans (sub_le_self _ (W_nonneg ..))
      (W_le hn (powerset_mono.mpr (erase_subset ..) hd))
  · intro d hd hh
    exact le_antisymm (by rw [diffW,W_zero hh]; exact sub_nonpos.mpr (W_nonneg ..))
      (diffW_le hp hd).1


theorem diffW_second (hp : p ∈ primes N) :
    second ((primes N).erase p) (diffW p (W N)) ≤ B N * (Real.log p)^2 := by
  have hsub := powerset_mono.mpr (erase_subset p (primes N))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ∑ d ∈ ((primes N).erase p).powerset, mass d ≤ B N from
      sum_le_sum_of_subset_of_nonneg hsub fun _ h _ => (mpos h).le) (sq_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (diffW_le hp hd).1 (diffW_le hp hd).2 2) (mpos (hsub hd)).le

theorem primes_card (N : ℕ) : (primes N).card ≤ N := by
  apply le_trans (card_le_card (show primes N ⊆ Icc 1 N from filter_subset ..))
  rw [Nat.card_Icc]; omega

theorem K_total (hn : 0 < N) :
    (1+4*((primes N).card:ℝ))*K N ≤ 62*(Real.log N)^2*error N := by
  have ht : 1+4*((primes N).card:ℝ) ≤ 5*N := by
    have : ((primes N).card:ℝ) ≤ N := by exact_mod_cast primes_card N
    linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
  apply le_trans (mul_le_mul_of_nonneg_right ht (K_nn N))
  have he : (N:ℝ) * Real.exp (2*U N) ≤ Real.exp (8.02*Real.log N) := by
    conv_lhs => lhs; rw [← Real.exp_log (by exact_mod_cast hn : (0:ℝ)<N)]
    rw [← Real.exp_add,Real.exp_le_exp,U]
    linarith [Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)]
  have hm := mul_le_mul_of_nonneg_right he
    (show 0 ≤ (Real.log N)^2 * B N ^ 20 by positivity)
  have hi : 0 ≤ Real.exp (8.02*Real.log N) * ((Real.log N)^2 * B N ^ 20) := by positivity
  unfold K U error
  unfold U at hm
  linarith only [hm,hi]


theorem first_lower (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    2.49 * B N * Real.log N ≤ first (primes N) (W N) := by
  apply le_trans _ (A_lower hn (U N))
  rw [mul_comm (2.49 : ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (B_pos N).le
  unfold U
  linarith [log_huge hz]

theorem second_lower (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    6 * (B N)^2 * (Real.log N)^2 ≤ (first (primes N) (W N))^2 := by
  have hp := B_pos N
  have ht := log_huge hz
  have h := pow_le_pow_left₀ (by
    have : 0 < Real.log N := by linarith
    positivity)
    (first_lower hn hz) 2
  linarith only [h,show 0 ≤ (B N)^2 * (Real.log N)^2 by positivity]

def short (u : ℝ) : Weight := fun s => cut u (height s)

theorem first_short (N : ℕ) (u : ℝ) : first (primes N) (short u) = G N u := (G_eq N u).symm

theorem second_short (N : ℕ) (u : ℝ) : second (primes N) (short u) = G N u := by
  rw [G_eq]
  refine sum_congr rfl fun d _ => ?_
  unfold short cut
  split <;> norm_num

theorem cost_short (hn : 0 < N) (hp : p ∈ band N) :
    4*cost (primes N) (short (level N p))^2 ≤ 2*error N*g p := by
  have h := cost_square (w:=short (level N p)) (u:=level N p) (W:=1)
    (Subset.refl (primes N)) zero_le_one
    (by intro d _; unfold short cut; split <;> norm_num)
    (by intro d _ h; exact if_neg h.not_ge)
  have ht : 0 < (p:ℝ) := by exact_mod_cast (mem_primes.mp (band_bounds hn hp).1).1.pos
  have he : 2*level N p = 8.02*Real.log N - Real.log p := by unfold level fee; ring
  rw [he,Real.exp_sub,Real.exp_log ht] at h
  norm_num at h
  unfold error g
  apply le_trans (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num))
  exact le_of_eq (by ring)

end
end SplitSieve

end A262954
