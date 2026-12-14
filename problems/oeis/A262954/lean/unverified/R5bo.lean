import R5bn
open OMA.S_oeis_a262954
namespace A262954
namespace Rows5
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
open Formula (OK Chosen poly)
variable {J : ℕ}

open Calibrated (Strong SetUp span middle top bottom last W₀ Quiet)
open Progressions (reach)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000
variable {R : ℕ}

open Covariance (Family Design Excess)
open RootMoment (drift Grid coef coef_pos major var_max bias_bound)
variable {L Q : ℕ}

open Covariance (far pairs aggregate join sign join_inj dev_eq pairs_sub larger insert_prod)

def low (r m : ℕ) := r^7220/m

theorem low_bound (hr : 0 < r) (hm : 0 < m) (ha : m ≤ r^3605) : r^3615 ≤ low r m := by
  rw [low,Nat.le_div_iff_mul_le hm]
  apply (Nat.mul_le_mul_left _ ha).trans
  rw [← pow_add]

theorem mid_bound (hr : 0 < r) (hu : U ∈ ({middle r,top r} : Finset ℕ)) :
    last r ≤ U := by
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact Nat.pow_le_pow_right hr (by decide : 1000 ≤ 3630)
  exact Nat.pow_le_pow_right hr (by decide : 1000 ≤ 10811)

theorem pool_cut (hd : d ⊆ primes (last r)) (hr : 0 < r) (ha : modulus d ≤ r^3605) (U : ℕ) :
    {p ∈ pool (last r) U | r^7220 < modulus (insert p d)} =
    pool (low r (modulus d)) U := by
  have hl : last r ≤ low r (modulus d) :=
    (Nat.pow_le_pow_right hr (by decide : 1000 ≤ 3615)).trans (low_bound hr (mod_pos hd) ha)
  ext p
  rw [mem_filter]
  constructor
  · rintro ⟨hp,he⟩
    rw [Covariance.modal (larger hd hp)] at he
    obtain ⟨h₁,h₂,h₃,_⟩ := mem_pool.mp hp
    exact mem_pool.mpr ⟨h₁,h₂,h₃,(Nat.div_lt_iff_lt_mul (mod_pos hd)).mpr he⟩
  intro hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pool.mp hp
  have ht : p ∈ pool (last r) U := mem_pool.mpr ⟨h₁,h₂,h₃,hl.trans_lt h₄⟩
  exact ⟨ht,by rw [Covariance.modal (larger hd ht)]; exact (Nat.div_lt_iff_lt_mul (mod_pos hd)).mp h₄⟩

theorem far_sum (hg : Strong Y r) (hc : Family Y r C) (U : ℕ) (F : Finset ℕ → ℝ) :
    ∑ e ∈ far C r U, F e =
      ∑ d ∈ C, ∑ p ∈ pool (low r (modulus d)) U, F (insert p d) := by
  rw [far,sum_filter,pairs,sum_image (join_inj hc.sizes),sum_product]
  refine sum_congr rfl fun d hd => ?_
  have ha : modulus d ≤ r^3605 := by exact_mod_cast (hc.sizes _ hd).2.trans hg.reach_bound
  rw [← pool_cut (hc.sizes _ hd).1 hg.toSetUp.pos ha,sum_filter]
  rfl

def amount (S : Finset ℕ) (n H : ℕ) (d : Finset ℕ) :=
  (∑ i ∈ range H, w (seen n i) d * uses n i S) -
    (H:ℝ)*w (rate n) d * ∑ p ∈ S, rate n p

theorem far_term (hd : d ⊆ primes (last r)) (hl : last r ≤ L)
    (hw : (2*H)^4 ≤ n) (U : ℕ) :
    ∑ p ∈ pool L U, sign (insert p d) * Covariance.dev H (insert p d) n =
      (-1:ℝ)^d.card * amount (pool L U) n H d := by
  have he (p : ℕ) (hp : p ∈ pool L U) : sign (insert p d)*Covariance.dev H (insert p d) n =
      (∑ i ∈ range H, signed (seen n i) d*seen n i p) -
        (H:ℝ)*(signed (rate n) d*rate n p) := by
    obtain ⟨ha,hb,hc,hq⟩ := mem_pool.mp hp
    have ht : insert p d ⊆ primes p := insert_subset (mem_primes.mpr ⟨ha,hb,le_rfl⟩)
      (hd.trans (primes_mono (hl.trans hq.le)))
    have hh := larger hd (mem_pool.mpr ⟨ha,hb,hc,hl.trans_lt hq⟩)
    rw [dev_eq hw ht,Formula.err,Formula.residue,mul_sub,mul_left_comm (sign _) (H:ℝ),mul_sum]
    simp only [one_mul,insert_prod hh]
  rw [sum_congr rfl he,sum_sub_distrib,sum_comm (s:=pool L U)]
  simp only [signed,amount,uses,mul_sub,mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  exact sum_congr rfl fun _ _ => by ring

end
end Rows5


end A262954
