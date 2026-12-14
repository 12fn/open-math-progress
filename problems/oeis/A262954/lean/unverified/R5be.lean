import R5bd
open OMA.S_oeis_a262954
namespace A262954
namespace Covariance
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s P₀ : ℕ} {S T d e : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {wt : Finset ℕ → ℝ}
open Progressions (select Fair unit_fair)
open RootMoment (points points_pos bias bias_eq zero_prog count_root)
open Shield (weight weight_nonneg weight_total weight_zero weighted_major)
variable {F : ℕ → ℕ → ℝ}

theorem mod_le (h : d ⊆ e) (he : e ⊆ primes N) : modulus d ≤ modulus e :=
  prod_le_prod_of_subset_of_one_le h (fun _ _ => Nat.zero_le _)
    (fun _ hp _ => (mem_primes.mp (he hp)).1.pos)

theorem joint_scaled (hd : d ⊆ primes N) (he : e ⊆ primes N)
    (hu : 8*modulus d*modulus e ≤ U) (H : ℕ) :
    (modulus d:ℝ)*modulus e*joint U H d e =
      (modulus (d ∩ e):ℝ)^2*joint U H (d ∩ e) (d ∩ e) := by
  have ht : 8*modulus e*modulus (d ∩ e) ≤ U := by
    rw [mul_right_comm]
    exact le_trans (by gcongr; exact mod_le inter_subset_left hd) hu
  rw [mul_comm (modulus d:ℝ),mul_assoc,joint_left hd he hu,joint_swap,
    mul_left_comm,joint_left he (inter_subset_left.trans hd) ht,
    inter_eq_right.mpr inter_subset_right,sq,mul_assoc]

theorem joint_bound (hd : d ⊆ primes N) (he : e ⊆ primes N)
    (hu : 8*modulus d*modulus e ≤ U) (H : ℕ) :
    |joint U H d e| ≤ fee d e * (2*(H:ℝ)*size U) := by
  have hp : 0 < (modulus d:ℝ) * modulus e := by exact_mod_cast mul_pos (mod_pos hd) (mod_pos he)
  have ht : 8*modulus (d ∩ e) ≤ U :=
    le_trans (Nat.mul_le_mul_left _ (mod_le inter_subset_left hd))
      ((Nat.le_mul_of_pos_right _ (mod_pos he)).trans hu)
  have ha := congrArg abs (joint_scaled hd he hu H)
  rw [abs_mul,abs_of_pos hp,abs_mul,abs_of_nonneg (sq_nonneg (modulus (d ∩ e):ℝ))] at ha
  rw [fee,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ ((modulus d:ℝ)*modulus e),
    ha,sq,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (joint_diag (inter_subset_left.trans hd) ht H)
    (Nat.cast_nonneg _)

theorem fee_left
    (ha : p ∉ d) (hb : p ∉ e) : fee (insert p d) e = fee d e / p := by
  have hi : insert p d ∩ e = d ∩ e := by ext; simp; grind
  rw [fee,hi,modal ha,Nat.cast_mul,fee,div_div]
  ring

theorem fee_both (hp : p ∈ primes N) (hd : d ⊆ primes N) (he : e ⊆ primes N)
    (ha : p ∉ d) (hb : p ∉ e) : fee (insert p d) (insert p e) = 2*fee d e / p := by
  have hi : insert p d ∩ insert p e = insert p (d ∩ e) := by ext; simp; grind
  have ht : p ∉ d ∩ e := fun h => ha (mem_inter.mp h).1
  have hv : 0 < (p:ℝ) := by exact_mod_cast (mem_primes.mp hp).1.pos
  have hh : 0 < (modulus d:ℝ) := by exact_mod_cast mod_pos hd
  have hu : 0 < (modulus e:ℝ) := by exact_mod_cast mod_pos he
  rw [fee,hi,modal ha,modal hb,modal ht,card_insert_of_notMem ht,pow_succ,fee]
  push_cast
  field_simp

end
end Covariance


end A262954
