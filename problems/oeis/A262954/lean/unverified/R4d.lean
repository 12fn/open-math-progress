import R4c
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

theorem many_negative (hk : 0 < K) (hg : Fine K (cutoff j)) (hf : ¬GoalAt n)
    (hn : (4*(cutoff j*H))^4 ≤ n) (hu : 8*n+1 ≤ (cutoff j)^K)
    (hh : (cutoff j)^498 ≤ H) :
    ∃ S ⊆ pool n H (cutoff j), H ≤ 2 * 2^(120*j) * (S.card+1) ∧
      ∀ i ∈ S, errorAt n (cutoff j) (panels K) i ≤ -(7*margin K/8) := by
  obtain ⟨S,hs,hc,hm⟩ := SplitSieve.misses_subset (pool n H (cutoff j)) hf
  refine ⟨S,hs,(many_rough n j hh).trans (Nat.mul_le_mul_left _ hc),fun i hi => ?_⟩
  exact error_neg hk hg hn hu (hs hi)
    (miss_zero hf (size_of_gap hg.1 hn) (pool_lt (hs hi)) (hm i hi))

variable {s : ℕ}

theorem large_negative (hs : 120*2^257+124 ≤ s) :
    ∃ J, ∀ n ≥ Bands.threshold s J, ¬GoalAt n →
      ∃ j ≥ J, Bands.threshold s j ≤ n ∧ n < Bands.threshold s (j+1) ∧
        ∃ S ⊆ pool n (Bands.span' s j) (cutoff j),
          Bands.span' s j ≤ 2 * 2^(120*j) * (S.card+1) ∧
          ∀ i ∈ S, errorAt n (cutoff j) (panels (241*s)) i ≤ -(7*margin (241*s)/8) := by
  obtain ⟨J,hJ⟩ := fine_eventually (by omega : 0 < 241*s)
  refine ⟨J,?_⟩
  intro n hn hf
  obtain ⟨j,hj,hl,hu⟩ := greedy_step (Bands.threshold s) (Bands.threshold_large (by omega)) hn
  refine ⟨j,hj,hl,hu,?_⟩
  rw [Bands.threshold,Bands.expand_span (by omega)] at hl
  exact many_negative (by omega) (hJ _ (hj.trans (Bands.index_le j))) hf hl
    (Bands.span_cap (by omega) hu) (Nat.pow_le_pow_right (lt_trans Nat.zero_lt_one (cutoff_le j))
      (by omega : 498 ≤ 30*s-1))

def endpoint (n Z : ℕ) := (8*n+1)/Z

theorem proper (hz : 1 < Z) (hb : Rough Z b) (h : b ≤ 8*n+1)
    (hd : d ∣ b) (ht : d < b) : d ≤ endpoint n Z := by
  have hp := Nat.pos_of_dvd_of_pos hd (by omega)
  have hn : b/d ≠ 1 := by
    intro he
    have hh := Nat.mul_div_cancel' hd
    rw [he,mul_one] at hh
    omega
  obtain ⟨p,hp',he⟩ := Nat.exists_prime_and_dvd hn
  have hi := (hb _ hp' (he.trans (Nat.div_dvd_of_dvd hd))).le.trans
    (Nat.le_of_dvd (Nat.div_pos ht.le hp) he)
  rw [endpoint,Nat.le_div_iff_mul_le (by omega)]
  exact (Nat.mul_le_mul_left d hi).trans ((Nat.mul_div_cancel' hd).le.trans h)

theorem endpoint_lt (hz : 1 < Z) (hn : (4*H)^4 ≤ n) (hi : i < H) :
    endpoint n Z < residual n i := by
  have hx : phase n + 2*i ≤ 2*H := by unfold phase; split <;> omega
  have hh := Nat.pow_le_pow_left hx 4
  have hu := Nat.div_mul_le_self (8*n+1) Z
  have hv := (Nat.mul_le_mul_left ((8*n+1)/Z) (show 2 ≤ Z from hz)).trans hu
  rw [mul_pow] at hn hh
  unfold Sift.residual endpoint
  omega


theorem proper_set (hz : 1 < Z) (hb : Rough Z b) (h : b ≤ 8*n+1)
    (ht : endpoint n Z < b) :
    {d ∈ rdiv Z b | 0 < d ∧ d ≤ endpoint n Z} = b.properDivisors := by
  ext d
  rw [mem_filter,rdiv,mem_filter,Nat.mem_divisors,Nat.mem_properDivisors]
  refine ⟨fun hh => ⟨hh.1.1.1,hh.2.2.trans_lt ht⟩,?_⟩
  exact fun hh => ⟨⟨⟨hh.1,by omega⟩,rough_of_dvd hb hh.1⟩,
    Nat.pos_of_dvd_of_pos hh.1 (by omega),proper hz hb h hh.1 hh.2⟩

theorem proper_sum (hz : 1 < Z) (hn : (4*H)^4 ≤ n)
    (hi : i ∈ pool n H Z) :
    Bands.window n Z 0 (endpoint n Z) i = (sigma 1 (residual n i):ℚ) - 1 := by
  have ht := endpoint_lt hz hn (pool_lt hi)
  have hb := pool_rough ((Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn) hi
  have hh : residual n i ≤ 8*n+1 := by unfold Sift.residual; omega
  have ho : (residual n i)%8 = 1 := by unfold Sift.residual; omega
  have hs : residual n i ∉ (residual n i).properDivisors := by simp [Nat.mem_properDivisors]
  have hc : chi 1 (residual n i) = 1 := by simp [DivSum.chi,DivSum.valid,ho]
  rw [Bands.window,proper_set hz hb hh ht,sigma,
    ← Nat.insert_self_properDivisors (res_pos n i).ne',sum_insert hs,hc]
  push_cast
  ring

theorem endpoint_pos (hz : 1 < Z) (hh : Z ≤ H) (hn : (4*H)^4 ≤ n) :
    0 < endpoint n Z := by
  have he := Nat.le_self_pow (by decide : 4 ≠ 0) (4*H)
  exact Nat.div_pos (by omega) (by omega)

theorem predict_eq (n Z Y : ℕ) :
    (Bands.predict n Z 0 Y:ℝ) = expected n Z Y := by
  have h : Bands.modSet Z 0 Y = roughSet Z Y := by
    ext a
    simp only [Bands.modSet,mem_rough,mem_filter,mem_Ioc,and_assoc]
  rw [Bands.predict,h,Rat.cast_sum]
  rfl

theorem predict_nn (hk : 0 < K) (hg : Fine K Z) (hu : 8*n+1 ≤ Z^K)
    (hh : Z ≤ H) (hn : (4*H)^4 ≤ n) :
    0 ≤ Bands.predict n Z 0 (endpoint n Z) := by
  have he := (margin_pos hk).le.trans (expected_lower hk hg (endpoint_pos hg.1 hh hn)
    ((Nat.div_le_self ..).trans hu) hu)
  rw [← predict_eq] at he
  exact_mod_cast he

end
end MainWeight


end A262954
