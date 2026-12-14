import R4d
open OMA.S_oeis_a262954
namespace A262954

namespace MainWeight
open Finset Sift Bilinear Straight
open scoped Classical
noncomputable section
variable {p n a d k K j i H Z X Y m b L R : ℕ}

open SplitSieve (point res_pos)
open Bands (leftEnd rightEnd)
open DivSum (chi sigma)

open Bands (window predict signed small modSet)
variable {s r : ℕ}

def normalized (n Z Y i : ℕ) : ℚ :=
  (window n Z 0 Y i - predict n Z 0 Y)/(1+predict n Z 0 Y)

theorem normalized_le (hz : 1 < Z) (hk : 8*n+1 ≤ Z^K)
    (hp : 0 ≤ predict n Z 0 Y) (i : ℕ) : |normalized n Z Y i| ≤ 2^K := by
  rw [normalized,abs_div,abs_of_pos (by positivity : (0:ℚ) < 1+predict n Z 0 Y),
    div_le_iff₀ (by positivity)]
  apply le_trans (abs_sub ..)
  rw [abs_of_nonneg hp,mul_add,mul_one]
  exact add_le_add (Bands.window_le hz hk 0 Y i)
    (le_mul_of_one_le_left hp (one_le_pow₀ (by norm_num)))

theorem normalized_sum (hf : ¬GoalAt n) (hn : (4*H)^4 ≤ n) (hz : 1 < Z)
    (hp : 0 ≤ predict n Z 0 (endpoint n Z)) :
    ∑ i ∈ pool n H Z, normalized n Z (endpoint n Z) i ≤
      8 - ((pool n H Z).card:ℚ) := by
  have h₁ := pool_sigma ((Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn) hf Z
  have h₂ : ∑ i ∈ pool n H Z, (sigma 1 (residual n i):ℚ) ≤ 8 := by
    have h := (Rat.cast_le (K:=ℝ) (p:=∑ i ∈ pool n H Z, (sigma 1 (residual n i):ℚ)) (q:=8))
    rw [← h]
    push_cast
    exact h₁
  let u := predict n Z 0 (endpoint n Z)
  have h₃ : 0 < 1+u := by unfold u; positivity
  have he (i : ℕ) (hi : i ∈ pool n H Z) :
      normalized n Z (endpoint n Z) i = (sigma 1 (residual n i):ℚ)/(1+u) - 1 := by
    rw [normalized,proper_sum hz hn hi]
    change (_-1-u)/(1+u) = _
    field_simp
    ring
  rw [sum_congr rfl he,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one]
  apply sub_le_sub _ le_rfl
  rw [div_le_iff₀ h₃]
  change 0 ≤ u at hp
  linarith only [hp,h₂]


theorem count_half (n j : ℕ) (hh : (cutoff j)^498 ≤ H) :
    H*density (blocked n) (primesTo (cutoff j)) ≤
      2*((pool n H (cutoff j)).card:ℚ) :=
  (sieve_half (a:=phase n) (m:=2) (sieve_primes n _)
    (fun _ hp => (Nat.coprime_primes (mem_primesTo.mp hp).2.1 Nat.prime_two).mpr
      (mem_primesTo.mp hp).2.2) hh).1

theorem scale_rat (j n : ℕ) (hh : (cutoff j)^498 ≤ H) :
    (2:ℚ)^124 ≤ H*density (blocked n) (primesTo (cutoff j)) := by
  have hb : 2^(120*j+124) ≤ H := by
    apply le_trans _ hh
    rw [cutoff,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j); omega)
  have he := Bands.scale_lower j n hb
  rw [← Rat.cast_le (K:=ℝ)]
  push_cast
  exact he

theorem not_flat (hk : 0 < K) (hg : Fine K (cutoff j)) (hf : ¬GoalAt n)
    (hn : (4*H)^4 ≤ n) (hu : 8*n+1 ≤ (cutoff j)^K)
    (hs : 120*2^257+124 ≤ s) (hl : K+124 ≤ 256*s)
    (hh : (cutoff j)^(4*s+498) ≤ H) :
    ¬flat H (cutoff j) (4*s) (normalized n (cutoff j) (endpoint n (cutoff j))) (Bands.small j) := by
  intro h
  have hz := hg.1
  have hh' := (Nat.pow_le_pow_right (by omega : 0 < cutoff j) (by omega : 498 ≤ 4*s+498)).trans hh
  have hp := predict_nn hk hg hu ((Nat.le_self_pow (by decide : 498 ≠ 0) _).trans hh') hn
  have ha : 0 ≤ Bands.small j := by unfold Bands.small; positivity
  have he := Bands.multi_flat ha (by positivity : (0:ℚ) ≤ 2^K)
    (fun i _ => normalized_le hz hu hp i) h hh hs n
  have hv := he.trans (mul_le_mul_of_nonneg_left (Bands.amount_flat n hl) (by positivity))
  have ht := (abs_le.mp hv).1.trans (normalized_sum hf hn hz hp)
  linarith only [ht,scale_rat j n hh',count_half n j hh']

theorem row_large (hk : 0 < K) (hg : Fine K (cutoff j)) (hf : ¬GoalAt n)
    (hn : (4*H)^4 ≤ n) (hu : 8*n+1 ≤ (cutoff j)^K)
    (hs : 120*2^257+124 ≤ s) (hl : K+124 ≤ 256*s)
    (hh : (cutoff j)^(4*s+498) ≤ H) :
    ∃ m ≤ (cutoff j)^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
      H/(m:ℚ)*Bands.small j <
      |∑ i ∈ line H m r, normalized n (cutoff j) (endpoint n (cutoff j)) i| := by
  have h := not_flat hk hg hf hn hu hs hl hh
  unfold flat at h
  push Not at h
  exact h

end
end MainWeight


end A262954
