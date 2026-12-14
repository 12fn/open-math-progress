import R4aw
open OMA.S_oeis_a262954
namespace A262954
namespace Explicit
open Finset Sift Bilinear LowFreq
open SplitSieve (live live_spec point padded pad_spec primes mem_primes modulus)
open RedLog (scale pool mem_pool pool_sub score model)
open A262954.Uniform (short short_mem roots)
open scoped Classical
noncomputable section
variable {p b n i j H X M q W A r m t : ℕ} {d S : Finset ℕ}

def heightGap (n : ℕ) (d : Finset ℕ) :=
  SplitSieve.ramp (scale n) d

def indices (n : ℕ) := short 3 (8*n+1)

theorem member (hd : d ∈ indices n) : d ⊆ pool 3 (8*n+1) := (short_mem.mp hd).1

theorem vanish_gap (hd : d ⊆ pool 3 (8*n+1)) (hu : 8*n+1 < modulus d) :
    heightGap n d = 0 := by
  have he := hd.trans (pool_sub ..)
  rw [heightGap,SplitSieve.ramp,Straight.mod_height he,max_eq_right]
  exact sub_nonpos.mpr (Real.log_le_log (by positivity : (0:ℝ)<↑(8*n+1:ℕ))
    (by exact_mod_cast hu.le))

theorem gap_bound (hd : d ∈ indices n) :
    0 ≤ heightGap n d ∧ heightGap n d ≤ scale n := by
  have he := (member hd).trans (pool_sub ..)
  exact ⟨le_max_right .., max_le (sub_le_self _
    (Straight.height_nn Straight.ps_pos (mem_powerset.mpr he))) (RedLog.scale_nn n)⟩

theorem truncate (a : ℕ → ℝ) (n : ℕ) :
    Straight.area (pool 3 (8*n+1)) a (scale n) =
      ∑ d ∈ indices n, Straight.w a d * heightGap n d := by
  symm
  apply sum_subset (filter_subset ..)
  intro d hd he
  have hv : 8*n+1 < modulus d := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hd,h⟩)
  rw [vanish_gap (mem_powerset.mp hd) hv,mul_zero]

theorem actual (n i : ℕ) (hd : d ⊆ pool 3 (8*n+1)) :
    Straight.w (RedLog.negRate n + RedLog.localDiff n i) d =
      Straight.atDiv n i (modulus d) := by
  have he := PairCut.prod_dvd_iff (b:=residual n i) hd
  rw [Straight.atDiv]
  split
  next h =>
    rw [← PairCut.mu_chi (by decide : 1 < 3) hd]
    refine prod_congr rfl fun p hp => ?_
    simp only [Pi.add_apply,RedLog.negRate,RedLog.localDiff,if_pos (he.mp h _ hp),RedLog.mu]
    ring
  next h =>
    have ht := mt he.mpr h
    push Not at ht
    obtain ⟨p,hp,ht⟩ := ht
    refine prod_eq_zero hp ?_
    simp [RedLog.negRate,RedLog.localDiff,ht]


def sequence (n r i : ℕ) := ∑ d ∈ indices n,
  (heightGap n d:ℂ)*packet n 3 r (modulus d) i

theorem packet_value (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H)
    (ht : t < H) (hd : d ∈ indices n) :
    packet n 3 r (modulus d) t =
      ((Straight.atDiv n (r+3*t) (modulus d) - Straight.gauss n (modulus d):ℝ):ℂ) := by
  have he := (member hd).trans (pool_sub ..)
  have hv := (phase_spec (fits hn) (by omega : r+3*t < 6*H)).1
  rw [packet_eq (by decide : 1 < 3) smooth_three (Straight.mod_rough he) (Straight.mod_val he)]
  simp only [Straight.block_iff (Straight.mod_val he) hv,Straight.atDiv,Straight.gauss]
  split <;> simp

theorem sequence_eq (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (ht : t < H) :
    sequence n r t = ((score n 3 (r+3*t)-model n 3:ℝ):ℂ) := by
  rw [RedLog.score_eq,RedLog.model,truncate,truncate,← sum_sub_distrib,Complex.ofReal_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [actual n _ (member hd),PairCut.neg_gauss (member hd),packet_value hn hr ht hd,
    ← sub_mul,Complex.ofReal_mul,mul_comm]

theorem constant_line (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hs : safe n r)
    (hc : clear n H r) (ht : t < H) :
    sequence n r t = -(model n 3:ℂ) := by
  rw [sequence_eq hn hr ht,score_zero hn hr hs hc ht,zero_sub,Complex.ofReal_neg]

theorem root_prod (n : ℕ) (hd : d ⊆ pool 3 (8*n+1)) :
    ((blocked n (modulus d)).card:ℝ) = Straight.w (roots n 3) d := by
  induction d using Finset.induction_on with
  | empty => simp [Straight.w,modulus]
  | @insert p d hp ih =>
    obtain ⟨ht,hd⟩ := insert_subset_iff.mp hd
    obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp ht
    have he := hd.trans (pool_sub ..)
    rw [show modulus (insert p d) = p*modulus d by rw [modulus,modulus,prod_insert hp],
      Local.blocked_mul ha.pos (Straight.mod_val he) (Straight.mod_coprime ha he hp),
      Nat.cast_mul,ih hd,Straight.w,Straight.w,prod_insert hp]
    exact congrArg (· * _) (show ((blocked n p).card:ℝ) = roots n 3 p from
      (if_pos ⟨hc,hb⟩).symm)

theorem count_roots (hn : 0 < n) :
    ∑ d ∈ indices n, ((blocked n (modulus d)).card:ℝ) ≤ ((8*n+1:ℕ):ℝ)/2 := by
  rw [sum_congr rfl (fun d (hd : d ∈ indices n) => root_prod n (member hd))]
  exact Uniform.mass_half (Uniform.roots_ok n 3 _) (by omega)

end
end Explicit


end A262954
