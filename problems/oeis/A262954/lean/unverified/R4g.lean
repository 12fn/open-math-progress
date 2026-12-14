import R4f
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

def divisorScale (j K : ℕ) := 2^(240*j+125)*cap K
def startAt (H m j K : ℕ) := H/(m*divisorScale j K)

theorem cap_pos (K : ℕ) : 0 < cap K := by unfold cap; positivity

theorem scale_pos (j K : ℕ) : 0 < divisorScale j K := by
  have := cap_pos K
  unfold divisorScale
  positivity

theorem scale_small (hj : K ≤ j) : divisorScale j K ≤ cutoff j ^ 498 := by
  rw [divisorScale,cap,← pow_add,cutoff,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (by have := Nat.lt_two_pow_self (n:=j); omega)

theorem line_fits (hj : K ≤ j) (hh : cutoff j^(4*s+498) ≤ H)
    (hm : m ≤ cutoff j^(4*s)) : m*divisorScale j K ≤ H := by
  rw [pow_add] at hh
  exact (Nat.mul_le_mul hm (scale_small hj)).trans hh

theorem small_fits (hr : r < m) (hh : cutoff j^(4*s+498) ≤ H)
    (hm : m ≤ cutoff j^(4*s)) : 1 ≤ H/(m:ℚ)*Bands.small j := by
  have hp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  rw [Bands.small,div_mul_div_comm,mul_one,one_le_div (by positivity)]
  have he : 2^(240*j+124) ≤ cutoff j^498 := by
    rw [cutoff,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j); omega)
  rw [pow_add] at hh
  exact_mod_cast (Nat.mul_le_mul hm he).trans hh

theorem start_fit (hr : r < m) (j H K : ℕ) :
    (startAt H m j K:ℚ)*cap K ≤ H/(m:ℚ)*Bands.small j/2 := by
  have hp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have he : (startAt H m j K:ℚ)*(m*(2^(240*j+125)*(cap K:ℚ))) ≤ H := by
    exact_mod_cast Nat.div_mul_le_self H (m*divisorScale j K)
  rw [show 240*j+125 = 240*j+124+1 by omega,pow_succ] at he
  rw [Bands.small,div_mul_div_comm,mul_one,div_div,le_div_iff₀ (by positivity)]
  linarith only [he]


theorem start_le (hz : 0 < Z) (hn : (4*H)^4 ≤ n) (hh : Z ≤ H) (m j K : ℕ) :
    startAt H m j K ≤ endpoint n Z := by
  apply le_trans (Nat.div_le_self ..)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < Z)).mpr
  have h₁ : 0 < 4*H := by omega
  have h₂ := (Nat.pow_le_pow_right h₁ (by decide : 2 ≤ 4)).trans hn
  rw [mul_pow,sq H] at h₂
  exact (Nat.mul_le_mul_left H hh).trans (by omega)

def Major (n H j K s : ℕ) :=
  ∃ m ≤ cutoff j^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
    H/(m:ℚ)*Bands.small j/2 <
      |diff n H m r (cutoff j) (startAt H m j K) (endpoint n (cutoff j))|

theorem force (hk : 0 < K) (hg : Fine K (cutoff j)) (hf : ¬GoalAt n)
    (hn : (4*H)^4 ≤ n) (hu : 8*n+1 ≤ (cutoff j)^K)
    (hs : 120*2^257+124 ≤ s) (hl : K+124 ≤ 256*s)
    (hh : (cutoff j)^(4*s+498) ≤ H) : Major n H j K s := by
  obtain ⟨m,hm,hsm,r,hr,he⟩ := row_large hk hg hf hn hu hs hl hh
  have h₁ : cutoff j ≤ H := (Nat.le_self_pow (by omega : 4*s+498 ≠ 0) _).trans hh
  have h₂ := start_le (lt_trans Nat.zero_lt_one hg.1) hn h₁ m j K
  have h₃ := diff_large ((Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn) hr
    (predict_nn hk hg hu h₁ hn) (small_fits hr hh hm) he
  have h₄ := (diff_small hg hu (h₂.trans ((Nat.div_le_self ..).trans hu)) hsm hr H).trans
    (start_fit hr j H K)
  rw [diff_split hg.1 n H m r h₂] at h₃
  refine ⟨m,hm,hsm,r,hr,?_⟩
  linarith only [h₃.trans_le (abs_add_le ..),h₄]


theorem large_centered (hs : 120*2^257+124 ≤ s) :
    ∃ J ≥ 241*s, ∀ n ≥ Bands.threshold s J, ¬GoalAt n →
      ∃ j ≥ J, Bands.threshold s j ≤ n ∧ n < Bands.threshold s (j+1) ∧
        Fine (241*s) (cutoff j) ∧ Major n (Bands.span s j) j (241*s) s := by
  obtain ⟨B,hB⟩ := fine_eventually (by omega : 0 < 241*s)
  refine ⟨max B (241*s),le_max_right ..,?_⟩
  intro n hn hf
  obtain ⟨j,hj,hl,hu⟩ := greedy_step (Bands.threshold s) (Bands.threshold_large (by omega)) hn
  have he := hB _ (((le_max_left ..).trans hj).trans (Bands.index_le j))
  have hz := cutoff_le j
  exact ⟨j,hj,hl,hu,he,force (by omega) he hf hl
    (Bands.span_cap (by omega) hu) hs (by omega)
    (Nat.pow_le_pow_right (by omega) (by omega : 4*s+498 ≤ 30*s))⟩

theorem start_large (hj : K ≤ j) (hm : m ≤ cutoff j^(4*s)) (hp : 0 < m)
    (hs : 120*2^257+124 ≤ s) : (cutoff j)^(25*s) ≤ startAt (Bands.span s j) m j K := by
  rw [startAt,Nat.le_div_iff_mul_le (Nat.mul_pos hp (scale_pos j K))]
  have hz := cutoff_le j
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm (scale_small hj)))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega : 25*s+(4*s+498) ≤ 30*s)

end
end MainWeight


end A262954
