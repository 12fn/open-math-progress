import R3p
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

variable {r : ℕ}

def radius (r : ℕ) := (2*r^81)^4

theorem radius_le (r : ℕ) : r ≤ radius r :=
  (Nat.le_self_pow (by decide : 81 ≠ 0) r).trans
    ((by omega : r^81 ≤ 2*r^81).trans (Nat.le_self_pow (by decide) _))

theorem exponent (hr : 0 < r) :
    Real.exp (8.1*Real.log ↑(r^10:ℕ)) = ↑(r^81:ℕ) := by
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,
    show (8.1:ℝ)*(10*Real.log r) = ((81:ℕ):ℝ)*Real.log r by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hr)]

theorem aux_log {j : ℕ} (hr : 0 < r) (hu : 8*n+1 ≤ 128*(2*r)^j) :
    Real.log (8*(n:ℝ)+1) ≤ Real.log 128+j*(Real.log 2+Real.log r) := by
  have hp : (0:ℝ)<8*(n:ℝ)+1 := by positivity
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast at hh
  have h := Real.log_le_log hp hh
  rwa [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (by positivity)] at h

theorem radius_log (hr : 0 < r) (hz : 100000*D ≤ Real.log (r^10:ℕ))
    (hn : n < radius (r+1)) :
    Real.log (8*(n:ℝ)+1) ≤ 32.5 * Real.log (r^10:ℕ) := by
  have hu : 8*n+1 ≤ 128*(2*r)^324 := by
    have he : radius (r+1) ≤ 16 * (2*r)^324 := by
      apply le_trans (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 81)) 4)
      rw [mul_pow,← pow_mul]
      norm_num
    exact (show ∀ w : ℕ, n < 16*w → 8*n+1 ≤ 128*w by intros; omega) _ (hn.trans_le he)
  have h := aux_log hr hu
  rw [Nat.cast_ofNat] at h
  have hl := log_huge hz
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl ⊢
  linarith only [h,hl,Real.log_two_lt_d9,Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<128)]


theorem good_many (n : ℕ) (hr : 0 < r) (hz : 100000*D ≤ Real.log (r^10:ℕ)) :
    2*r^80 ≤ (good n (r^10) (r^81)).card := by
  have hb := B_pos (r^10)
  have hn := pow_pos hr 10
  have hm : 80*B (r^10) ≤ r := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num) hb.ne']
    have hh := B_log hn hz
    have ht := log_huge hz
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hh ht
    linarith only [hh,ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<80)]
  have hg := good_lower n hn hz (exponent hr).le
  have hx : 2*(r:ℝ)^80 ≤ (good n (r^10) (r^81)).card := by
    apply le_of_mul_le_mul_right _ hb
    apply le_trans _ hg
    rw [Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ (r:ℝ)^80 by positivity)]
  exact_mod_cast hx

theorem misses_subset (s : Finset ℕ) (hf : ¬GoalAt n) :
    ∃ t : Finset ℕ, t ⊆ s ∧ s.card ≤ t.card + 1 ∧ ∀ i ∈ t, ¬∃ y, P n (point n i) y := by
  classical
  let t := {i ∈ s | ¬∃ y, P n (point n i) y}
  refine ⟨t,filter_subset ..,?_,fun i hi => (mem_filter.mp hi).2⟩
  by_contra! he
  have hl := le_card_sdiff t s
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (s \ t).card by omega)
  have h (a : ℕ) (ha : a ∈ s \ t) : ∃ y, P n (point n a) y := by
    by_contra ha'
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,ha'⟩)
  obtain ⟨u,hu⟩ := h i hi
  obtain ⟨v,hv⟩ := h j hj
  exact hf (ofTwo hu hv (.inl (by unfold point; omega)))


theorem failure_sieve (hr : 0 < r) (hz : 100000*D ≤ Real.log (r^10:ℕ))
    (hn : radius r ≤ n) (hu : n < radius (r+1)) (hf : ¬GoalAt n) :
    ∃ t : Finset ℕ, r^80 ≤ t.card ∧ ∀ i ∈ t, i < r^81 ∧
      (¬∃ y, P n (point n i) y) ∧
      (∀ p ∈ reds (residual n i), r^10 < p) ∧
      (reds (residual n i)).card < 6 ∧
      (∀ k b : ℕ, k^2*b = residual n i → Squarefree b →
        ((reds b).card = 2 ∨ (reds b).card = 4) ∧ ∀ p ∈ reds b, r^10 < p) := by
  obtain ⟨t,hs,hc,ht⟩ := misses_subset (good n (r^10) (r^81)) hf
  refine ⟨t,?_,?_⟩
  · have := good_many n hr hz
    have := pow_pos hr 80
    omega
  intro i hi
  have hl := (mem_filter.mp (hs hi)).1
  have hn' : (2*(r^81))^4 ≤ n := hn
  have hm := radius_log hr hz hu
  have hp : 0 < Real.log (r^10:ℕ) := by linarith [log_huge hz]
  exact ⟨(live_spec.mp hl).1,ht i hi,fun p h => (red_hit hn' hl (dvd_refl _) h).1,
    reds_small (pow_pos hr 10) hp hn' hm (hs hi) (dvd_refl _),
    fun k b he hb => reds_cases (pow_pos hr 10) hp hn' hm (hs hi) he hb (ht i hi)⟩


theorem failure_scale (hn : radius ⌈Real.exp (100000*D)⌉₊ ≤ n) :
    ∃ r : ℕ, 0 < r ∧ 100000*D ≤ Real.log (r^10:ℕ) ∧ radius r ≤ n ∧ n < radius (r+1) := by
  obtain ⟨r,hr,h,h'⟩ := greedy_step radius radius_le hn
  have hp : Real.exp (100000*D) ≤ r :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have ht : 0 < (r:ℝ) := (Real.exp_pos _).trans_le hp
  refine ⟨r,by exact_mod_cast ht,?_,h,h'⟩
  apply le_trans _ (Real.log_le_log (Real.exp_pos _) (hp.trans
    (by exact_mod_cast Nat.le_self_pow (by decide : 10 ≠ 0) r)))
  rw [Real.log_exp]

end
end SplitSieve

end A262954
