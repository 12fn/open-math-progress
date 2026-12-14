import R5bp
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

theorem unique_root (hp : p ∈ primes N) (ha : a ∈ blocked n p) (hb : b ∈ blocked n p)
    (hl : a+b < p) : a = b := by
  have hp' := (mem_primes.mp hp).1
  have : Fact p.Prime := ⟨hp'⟩
  have he := Nat.ModEq.cancel_left_of_coprime (Covariance.coprime_eight hp).gcd_eq_one
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hv := (ZMod.natCast_eq_natCast_iff ..).mpr he
  push_cast at hv
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (fourth_pair hp' (mem_primes.mp hp).2.1 hv) with h|h
  · exact ((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt (by omega) (by omega)
  have ht : ((a+b:ℕ):ZMod p) = 0 := by rw [Nat.cast_add,h,neg_add_cancel]
  have hu := (ZMod.natCast_eq_zero_iff ..).mp ht
  have hh := Nat.eq_zero_of_dvd_of_lt hu hl
  omega

theorem short_point (hi : i ∈ range H) (n : ℕ) : point n i < 2*H := by
  have := mem_range.mp hi
  unfold point phase
  split <;> omega

theorem unique_hit (hp : p ∈ primes N) (hw : (2*H)^4 ≤ n) (ht : 4*H ≤ p)
    (hi : i ∈ range H) (hj : j ∈ range H)
    (ha : p ∣ Sift.residual n i) (hb : p ∣ Sift.residual n j) : i = j := by
  have hx (k : ℕ) (hk : k ∈ range H) (hd : p ∣ Sift.residual n k) :
      point n k ∈ blocked n p := by
    have hh := (residue_divides (mem_primes.mp hp).1 (phase_spec hw (mem_range.mp hk)).1).mpr hd
    change point n k % p ∈ blocked n p at hh
    rwa [Nat.mod_eq_of_lt (show point n k < p by have := short_point hk n; omega)] at hh
  have hh := unique_root hp (hx i hi ha) (hx j hj hb)
    (by have := short_point hi n; have := short_point hj n; omega)
  unfold point at hh
  omega

def chain (n : ℕ) (S : Finset ℕ) := ∏ i ∈ S, Sift.residual n i

theorem count_hit (hp : p ∈ primes N) (hw : (2*H)^4 ≤ n) (ht : 4*H ≤ p) (hs : S ⊆ range H) :
    ∑ i ∈ S, seen n i p = if p ∣ chain n S then (1:ℝ) else 0 := by
  simp only [chain,(Nat.prime_iff.mp (mem_primes.mp hp).1).dvd_finsetProd_iff]
  split
  next he =>
    obtain ⟨i,hi,ha⟩ := he
    rw [sum_eq_single_of_mem i hi]
    · exact if_pos ha
    intro j hj hne
    exact if_neg fun hb => hne (unique_hit hp hw ht (hs hj) (hs hi) hb ha)
  next he => exact sum_eq_zero fun i hi => if_neg (fun h => he ⟨i,hi,h⟩)

def indices (H m a : ℕ) := (range H).filter fun i => i%m = a

def omegaAt (n H m a L U : ℕ) :=
  #{p ∈ pool L U | p ∣ chain n (indices H m a)}

theorem row_eq (hw : (2*H)^4 ≤ n) (ht : 4*H ≤ L) (U m a : ℕ) :
    row H m a (fun i => uses n i (pool L U)) = (omegaAt n H m a L U:ℝ) := by
  rw [row]
  simp only [uses]
  rw [sum_comm,omegaAt,← sum_boole]
  apply sum_congr rfl
  intro p hp
  obtain ⟨ha,hb,hc,hd⟩ := mem_pool.mp hp
  exact count_hit (mem_primes.mpr ⟨ha,hb,hc⟩) hw (ht.trans hd.le) (filter_subset ..)

end
end Rows5


end A262954
