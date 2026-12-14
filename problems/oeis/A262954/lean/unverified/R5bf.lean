import R5be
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

theorem fee_product (hs : S ⊆ primes N) :
    (∑ d ∈ S.powerset, ∑ e ∈ S.powerset, fee d e) =
    ∏ p ∈ S, (1+4/(p:ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp [fee,modulus]
  | @insert p S hp ih =>
    obtain ⟨hp',hs⟩ := insert_subset_iff.mp hs
    rw [prod_insert hp,← ih hs,sum_powerset_insert hp,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_powerset_insert hp,sum_powerset_insert hp,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun e he => ?_
    have h₁ : p ∉ d := fun h => hp (mem_powerset.mp hd h)
    have h₂ : p ∉ e := fun h => hp (mem_powerset.mp he h)
    rw [fee_swap d (insert p e),fee_left h₂ h₁,fee_swap e d,fee_left h₁ h₂,
      fee_both hp' ((mem_powerset.mp hd).trans hs) ((mem_powerset.mp he).trans hs) h₁ h₂]
    ring

theorem fee_sum (hs : C ⊆ (primes N).powerset) :
    (∑ d ∈ C, ∑ e ∈ C, fee d e) ≤ B N ^ 2 := by
  apply (sum_le_sum fun d _ => sum_le_sum_of_subset_of_nonneg hs
    (fun e _ _ => fee_nn d e)).trans
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sum_nonneg
    fun _ _ => fee_nn ..)).trans
  rw [fee_product (Subset.refl _),B_prod,← prod_pow]
  refine prod_le_prod (fun p hp => by positivity) fun p hp => ?_
  have he := (log_odds_range hp).1.trans (log_odds_range hp).2
  rw [g,div_eq_mul_inv] at he
  rw [div_eq_mul_inv]
  linarith only [he,sq_nonneg (odds p)]

structure Box (N U : ℕ) (C : Finset (Finset ℕ)) : Prop where
  supp : ∀ d ∈ C, d ⊆ primes N
  fits : ∀ d ∈ C, 8*modulus d^2 ≤ U

theorem Box.fits_pair (hc : Box N U C) (hd : d ∈ C) (he : e ∈ C) :
    8*modulus d*modulus e ≤ U := by
  rw [mul_assoc]
  rcases le_total (modulus d) (modulus e) with h|h
  · apply le_trans _ (hc.fits e he)
    rw [sq]
    gcongr
  apply le_trans _ (hc.fits d hd)
  rw [sq]
  gcongr

def aggregate (C : Finset (Finset ℕ)) (wt : Finset ℕ → ℝ) (H n : ℕ) :=
  ∑ d ∈ C, wt d * dev H d n

theorem expand (C : Finset (Finset ℕ)) (wt : Finset ℕ → ℝ) (H U : ℕ) :
    avg U (fun n => (aggregate C wt H n)^2) =
      ∑ d ∈ C, ∑ e ∈ C, wt d*wt e*joint U H d e := by
  have he (n : ℕ) : (aggregate C wt H n)^2 =
      ∑ d ∈ C, ∑ e ∈ C, wt d*wt e*(dev H d n*dev H e n) := by
    rw [sq,aggregate,sum_mul]
    exact sum_congr rfl fun d _ => by rw [mul_sum]; apply sum_congr rfl; intros; ring
  simp only [he]
  rw [avg_sum U C (fun d n => ∑ e ∈ C, wt d*wt e*(dev H d n*dev H e n))]
  refine sum_congr rfl fun d _ => ?_
  rw [avg_sum U C (fun e n => wt d*wt e*(dev H d n*dev H e n))]
  exact sum_congr rfl fun e _ => avg_mul _ _ _


theorem Box.moment (hc : Box N U C) (hu : 0 < U)
    (hw : ∀ d ∈ C, |wt d| ≤ 1) (H : ℕ) :
    avg U (fun n => (aggregate C wt H n)^2) ≤ B N^2 * (2*(H:ℝ)*size U) := by
  have hs : C ⊆ (primes N).powerset := fun d hd => mem_powerset.mpr (hc.supp d hd)
  rw [expand]
  apply le_trans _ (mul_le_mul_of_nonneg_right (fee_sum hs)
    (mul_nonneg (by positivity) (size_pos hu).le))
  simp only [sum_mul]
  refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  apply le_trans _ (joint_bound (hc.supp d hd) (hc.supp e he) (hc.fits_pair hd he) H)
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_mul (hw d hd) (hw e he) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem Box.energy (hc : Box N U C) (hu : 0 < U)
    (hw : ∀ d ∈ C, |wt d| ≤ 1) (H : ℕ) :
    ∑ n ∈ range U, aggregate C wt H n ^ 2 ≤ 128*(U:ℝ)*H*B N^2 := by
  have hh := weighted_major hu (Nat.factorial_pos U) (rfl : points U = _)
    (fun n => aggregate C wt H n ^ 2) (fun _ => sq_nonneg _)
  have hf := Nat.factorial_pos U
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (U.factorial:ℝ)^2)
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (hc.moment hu hw H) (by norm_num : (0:ℝ) ≤ 4)).trans
  unfold size points
  push_cast
  exact le_of_eq (by ring)

theorem Box.sparse (hc : Box N U C) (hu : 0 < U)
    (hw : ∀ d ∈ C, |wt d| ≤ 1) (hs : S ⊆ range U) (hx : 0 ≤ x)
    (he : ∀ n ∈ S, x ≤ aggregate C wt H n) :
    S.card * x^2 ≤ 128*(U:ℝ)*H*B N^2 := by
  apply le_trans _ (hc.energy hu hw H)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  have ht := sum_le_sum fun n hn => pow_le_pow_left₀ hx (he n hn) 2
  simpa only [sum_const,nsmul_eq_mul] using ht

end
end Covariance


end A262954
