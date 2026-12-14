import R5cc
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

theorem keep_mass (n N H : ℕ) :
    ∑ i ∈ range H, keep N (seen n i) = ((clean n N H).card:ℝ) := by
  have he (i : ℕ) (hi : i ∈ range H) :
      keep N (seen n i) = if i ∈ clean n N H then (1:ℝ) else 0 := by
    split
    next h => exact Formula.keep_clean h
    next h =>
      rw [clean_spec] at h
      obtain ⟨p,hp,hq⟩ := not_forall₂.mp
        (show ¬∀ p ∈ primes N, ¬p ∣ Sift.residual n i from fun ht => h ⟨mem_range.mp hi,ht⟩)
      exact prod_eq_zero hp (by simp [seen,not_not.mp hq])
  rw [sum_congr rfl he,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr]
  exact filter_subset ..

theorem poly_lower (hc : Fence false N A b₀ G) (n H : ℕ) :
    Formula.total G n H (fun _ => 1) ≤ (clean n N H).card := by
  rw [← keep_mass,Formula.total]
  refine sum_le_sum fun i _ => ?_
  rw [mul_one]
  have hh := hc.onCube _ (seen_nn n i) (Formula.seen_top n i)
  simpa only [dir,Bool.false_eq_true,if_false,neg_nonpos,sub_nonneg] using hh

theorem poly_rate (hc : Fence false N A b₀ G) (hb : b₀ n ≤ 0.98/B N) :
    0.02*volume n N ≤ poly G (rate n) := by
  have he := (hc.onRate n).trans (mul_le_mul_of_nonneg_right hb
    (mul_pos (volume_pos n N) (B_pos N)).le)
  have hp := B_pos N
  rw [dir,if_neg (by decide : ¬false = true),show 0.98/B N*(volume n N*B N) =
    0.98*volume n N by field_simp] at he
  linarith only [he]

def space (Y N : ℕ) := reach Y (2.084*Real.log N)

def Lower (Y N : ℕ) (G : Finset (Finset ℕ)) :=
  Fence false N (space Y N) (fun _ => 0.98/B N) G

theorem lower_exists (hy : 0 < Y) (hl : 100000*D ≤ Real.log Y) (hn : Y ≤ N) :
    ∃ G, Lower Y N G := by
  have hx := level_ok hy hl hn
  have hc : Can false Y N (2.084*Real.log N) :=
    ⟨hy,hl,hn,by norm_num [start]; linarith only [hx]⟩
  exact (Formula.fromCan hc).weaken le_rfl
    (allowance_low (coeff_pos (by linarith only [log_huge hl])) hx)

theorem agg_eq (hc : OK N A G) (hw : (2*H)^4 ≤ n) :
    aggregate G sign H n = (H:ℝ)*poly G (rate n) - Formula.total G n H (fun _ => 1) := by
  rw [← neg_sub,Formula.signed_error,← sum_neg_distrib,aggregate]
  refine sum_congr rfl fun d hd => ?_
  rw [Covariance.dev_eq hw (hc d hd).1,sign,neg_mul]

theorem agg_small (hc : OK N A G) (hw : (2*H)^4 ≤ n) (ha : 0 ≤ A) :
    aggregate G sign H n ≤ A * B N := by
  rw [agg_eq hc hw]
  exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact Formula.center_base hw hc ha)

end
end LastPair


end A262954
