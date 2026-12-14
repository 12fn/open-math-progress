import R3h
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

theorem primes_mono {M N : ℕ} (h : M ≤ N) : primes M ⊆ primes N := by
  intro p hp
  obtain ⟨ha,hb,hc⟩ := mem_primes.mp hp
  exact mem_primes.mpr ⟨ha,hb,hc.trans h⟩

def Q (N : ℕ) := ∑ p ∈ primes N, g p * Real.log p

theorem Q_bounds {N : ℕ} (hn : 0 < N) : Real.log N-C ≤ Q N ∧ Q N ≤ Real.log N+C := by
  unfold Q C
  constructor <;> linarith [g_lower hn,g_sum hn,surplus_nn]

theorem prefix_sum {w : ℕ → ℝ} (N : ℕ) :
    2 * (∑ p ∈ primes N, w p * (∑ q ∈ primes p, w q)) =
    (∑ p ∈ primes N, w p)^2 + ∑ p ∈ primes N, (w p)^2 := by
  let L := fun p q => if q ≤ p then w p * w q else 0
  have hh : ∑ p ∈ primes N, w p * (∑ q ∈ primes p, w q) =
      ∑ p ∈ primes N, ∑ q ∈ primes N, L p q := by
    apply sum_congr rfl
    intro p hp
    unfold L
    rw [← sum_filter,mul_sum]
    have he : (primes N).filter (· ≤ p) = primes p := by
      ext q
      simp only [mem_filter,mem_primes]
      have := (mem_primes.mp hp).2.2
      grind
    rw [he]
  rw [hh,two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib,pow_two,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_add_distrib,mul_sum]
  have hi : (w p)^2 = ∑ q ∈ primes N, if q=p then (w p)^2 else 0 := by simp [hp]
  rw [hi,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold L
  rcases lt_trichotomy q p with h|h|h
  · simp [h.le,h.not_ge,h.ne]
  · subst q; simp [pow_two]
  · simp [h.le,h.not_ge,h.ne',mul_comm]


theorem log_le_num {p : ℕ} (hp : 0 < p) : Real.log p ≤ p :=
  (Real.log_le_sub_one_of_pos (by exact_mod_cast hp : (0:ℝ) < p)).trans (by linarith)

theorem Q_square {N : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    ∑ p ∈ primes N, g p * (Real.log p)^2 ≤ 0.501 * (Real.log N)^2 := by
  let w := fun p : ℕ => g p * Real.log p
  have hp (p : ℕ) (h : p ∈ primes N) : 0 ≤ w p :=
    mul_nonneg (g_range h).1.le (log_nn h)
  have hd : ∑ p ∈ primes N, (w p)^2 ≤ 2*Q N := by
    change _ ≤ 2 * ∑ p ∈ primes N, w p
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (hp p h)
    have ha := (mem_primes.mp h).1.pos
    calc
      _ ≤ g p * p := mul_le_mul_of_nonneg_left (log_le_num ha) (g_range h).1.le
      _ = 2 := div_mul_cancel₀ _ (by exact_mod_cast ha.ne')
  have he : ∑ p ∈ primes N, g p * (Real.log p)^2 ≤
      (∑ p ∈ primes N, w p * Q p) + C*Q N := by
    change _ ≤ _ + C * ∑ p ∈ primes N, w p
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p h => ?_
    rw [sq,← mul_assoc,mul_comm C,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith [(Q_bounds (mem_primes.mp h).1.pos).1]) (hp p h)
  have hh : 2*(∑ p ∈ primes N, w p*Q p) = (Q N)^2 + ∑ p ∈ primes N, (w p)^2 :=
    prefix_sum N
  have hq : 0 ≤ Q N := sum_nonneg hp
  have ht : Q N ≤ 1.00001 * Real.log N := by
    unfold D at hz
    linarith [(Q_bounds hn).2]
  have hs := pow_le_pow_left₀ hq ht 2
  have hb := mul_le_mul (show D ≤ 0.00001 * Real.log N by linarith) ht hq
    (by linarith [D_ge])
  unfold D at hb
  linarith only [hb,hs,hh,hd,he,sq_nonneg (Real.log N)]


def R (N : ℕ) := ∑ p ∈ primes N, g p

theorem Q_step (t : ℕ) : Q (t+1) - Q t = (R (t+1) - R t)* Real.log (t+1:ℕ) := by
  unfold R Q
  rw [← sum_sdiff_eq_sub (primes_mono t.le_succ),
    ← sum_sdiff_eq_sub (primes_mono t.le_succ),sum_mul]
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_sdiff,mem_primes] at hp
  rw [show p=t+1 by grind]


def E (Y t : ℕ) := Real.log t - Real.log Y + 2*C - (Q t-Q Y)

theorem E_nn {Y t : ℕ} (hy : 0 < Y) (ht : 0 < t) : 0 ≤ E Y t := by
  unfold E
  linarith [(Q_bounds ht).2,(Q_bounds hy).1]

theorem E_step {Y t : ℕ} (hy : 0 < Y) (ht : 0 < t) (hl : 0 < Real.log t) :
    R (t+1) + E Y (t+1) / Real.log (t+1:ℕ) ≤
    R t + E Y t / Real.log t + (Real.log (Real.log (t+1:ℕ)) - Real.log (Real.log t)) := by
  have hm : Real.log t ≤ Real.log (t+1:ℕ) :=
    Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast t.le_succ)
  have hp := hl.trans_le hm
  have he : E Y t / Real.log (t+1:ℕ) ≤ E Y t / Real.log t :=
    div_le_div_of_nonneg_left (E_nn hy ht) hl hm
  have h := Real.log_le_sub_one_of_pos (div_pos hl hp)
  rw [Real.log_div hl.ne' hp.ne'] at h
  have hi : R (t+1) + E Y (t+1) / Real.log (t+1:ℕ) =
      R t + E Y t / Real.log (t+1:ℕ) + (1-Real.log t / Real.log (t+1:ℕ)) := by
    unfold E
    field_simp
    linarith only [Q_step t]
  linarith only [hi,he,h]

theorem R_bound {Y N : ℕ} (hy : 0 < Y) (hl : 0 < Real.log Y) (hn : Y ≤ N) :
    R N - R Y ≤ Real.log (Real.log N) - Real.log (Real.log Y) + 2*C/Real.log Y := by
  have hm (t : ℕ) (ht : Y ≤ t) : 0 < Real.log t :=
    hl.trans_le (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast ht))
  have h : R N + E Y N / Real.log N ≤
      R Y + 2*C/Real.log Y + (Real.log (Real.log N)-Real.log (Real.log Y)) := by
    induction N, hn using Nat.le_induction with
    | base => simp [E]
    | succ t ht ih => linarith only [ih,E_step hy (hy.trans_le ht) (hm t ht)]
  linarith only [h,div_nonneg (E_nn hy (hy.trans_le hn)) (hm N hn).le]


theorem R_bound_pow {N : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    {k : ℕ} (hk : 0 < k) :
    R (N^k) - R N ≤ Real.log k + 0.00002 := by
  have ht : 0 < Real.log N := by linarith [D_ge]
  apply le_trans (R_bound hn ht (Nat.le_self_pow hk.ne' N))
  rw [Nat.cast_pow,Real.log_pow, Real.log_mul (by exact_mod_cast hk.ne') ht.ne']
  have he : 2*C/Real.log N ≤ 0.00002 := by
    rw [div_le_iff₀ ht]
    unfold D at hz
    linarith
  linarith

def band (N : ℕ) := primes (N^8) \ primes N

theorem band_bounds {N p : ℕ} (hn : 0 < N) (hp : p ∈ band N) :
    p ∈ primes (N^8) ∧ N < p ∧ Real.log N < Real.log p ∧ Real.log p ≤ 8 * Real.log N := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨ht,hm,he⟩ := mem_primes.mp ha
  have hl : N < p := lt_of_not_ge (fun h => hb (mem_primes.mpr ⟨ht,hm,h⟩))
  refine ⟨ha,hl,Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast hl),?_⟩
  simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using
    Real.log_le_log (by exact_mod_cast ht.pos : (0:ℝ) < p) (by exact_mod_cast he : (p:ℝ) ≤ ↑(N^8:ℕ))

theorem R_eight {N : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    ∑ p ∈ band N, g p ≤ 2.08 := by
  rw [band,sum_sdiff_eq_sub (primes_mono (Nat.le_self_pow (by decide) N))]
  change R (N^8)-R N ≤ _
  apply le_trans (R_bound_pow hn hz (by decide))
  rw [show ((8:ℕ):ℝ) = (2:ℝ)^3 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]


def fee (N p : ℕ) : ℝ := 8*Real.log N - Real.log p

theorem band_main {N : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    ∑ p ∈ band N, g p * max (4*Real.log N) (fee N p) ≤ 10.88 * Real.log N := by
  have ht : 0 < Real.log N := by linarith [D_ge]
  have hr : R (N^4) - R N ≤ 1.387 := by
    apply le_trans (R_bound_pow hn hz (by decide))
    rw [show ((4:ℕ):ℝ) = (2:ℝ)^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hq : 2.999 * Real.log N ≤ Q (N^4) - Q N := by
    have h := (Q_bounds (pow_pos hn 4)).1
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h
    unfold D at hz
    linarith only [h,(Q_bounds hn).2,hz,C_ge]
  have he (p : ℕ) (hp : p ∈ band N) :
      g p * max (4*Real.log N) (fee N p) = g p * (4*Real.log N) +
        if p ≤ N^4 then g p * (4*Real.log N) - g p * Real.log p else 0 := by
    have hs := (mem_primes.mp (band_bounds hn hp).1).1.pos
    unfold fee
    split
    next h =>
      have hb := Real.log_le_log (by exact_mod_cast hs : (0:ℝ) < p)
        (by exact_mod_cast h : (p:ℝ) ≤ ↑(N^4:ℕ))
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hb
      rw [max_eq_right (by linarith)]
      ring
    next h =>
      have hb := Real.log_le_log (by exact_mod_cast pow_pos hn 4 : (0:ℝ) < ↑(N^4:ℕ))
        (by exact_mod_cast le_of_not_ge h : ((N^4:ℕ):ℝ) ≤ ↑p)
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hb
      rw [max_eq_left (by linarith),add_zero]
  have hf : (band N).filter (· ≤ N^4) = primes (N^4) \ primes N := by
    have hb : N^4 ≤ N^8 := Nat.pow_le_pow_right hn (by decide)
    ext p
    simp only [band,mem_filter,mem_sdiff,mem_primes]
    grind
  have hm := primes_mono (Nat.le_self_pow (by decide : 4 ≠ 0) N)
  rw [sum_congr rfl he,sum_add_distrib,← sum_filter,hf,sum_sub_distrib,
      ← sum_mul,← sum_mul,sum_sdiff_eq_sub hm,sum_sdiff_eq_sub hm]
  change (∑ p ∈ band N, g p) * _ + ((R (N^4)-R N)*_ - (Q (N^4)-Q N)) ≤ _
  linarith only [hq,mul_le_mul_of_nonneg_right hr ht.le,
    mul_le_mul_of_nonneg_right (R_eight hn hz) ht.le,ht]


def level (N p : ℕ) := (fee N p + 0.02*Real.log N) / 2

theorem fee_bounds {N p : ℕ} (hn : 0 < N) (hp : p ∈ band N) :
    0 ≤ fee N p ∧ fee N p ≤ 7*Real.log N ∧ Real.log N ≤ 100*level N p := by
  obtain ⟨_,_,ha,hb⟩ := band_bounds hn hp
  unfold level fee
  constructor
  · linarith
  constructor <;> linarith

theorem fee_B {N p : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N) (hp : p ∈ band N) :
    fee N p * B N ≤ 1.26 * max (4*Real.log N) (fee N p) * G N (level N p) := by
  obtain ⟨ha,_,hb⟩ := fee_bounds hn hp
  have hg : 0 ≤ G N (level N p) := zero_le_one.trans (G_ge (by linarith [D_ge]) N)
  rcases le_total (level N p) (2*Real.log N) with h|h
  · have hm := mul_le_mul_of_nonneg_right (le_max_left (4*Real.log N) (fee N p)) hg
    have hf : fee N p ≤ 2*level N p := by unfold level; linarith [D_ge]
    linarith only [hm,G_small hn hz hb h,mul_le_mul_of_nonneg_right hf (zero_le_one.trans (B_ge N))]
  · have hm := mul_le_mul_of_nonneg_right (le_max_right (4*Real.log N) (fee N p)) hg
    linarith only [hm,mul_le_mul_of_nonneg_left (G_large hn hz h) ha]

end
end SplitSieve

end A262954
