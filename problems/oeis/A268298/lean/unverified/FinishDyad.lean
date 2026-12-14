import Extra
import Dyad
open Finset OMA.S_oeis_a268298
namespace A268298

def fastMag (P v : ℕ) := if P/v < v-1 then 0 else fastC (P/v) (v-1)

def fastSum (P v : ℕ) : ℕ → ℕ
  | 0 => fastMag P v
  | i+1 => fastSum P v i + fastMag P (v*2^(i+1))

lemma fastMag_eq (P v : ℕ) : fastMag P v = mag P v := by
  unfold fastMag mag
  split
  · exact (Nat.choose_eq_zero_of_lt (by assumption)).symm
  · exact (Nat.choose_eq_descFactorial_div_factorial _ _).symm

lemma fastSum_eq (P v r : ℕ) : fastSum P v r = subtotal P v r := by
  induction r with
  | zero => simp [fastSum,fastMag_eq,subtotal]
  | succ i ih =>
    rw [fastSum,ih,fastMag_eq,subtotal,subtotal,sum_range_succ _ (i+1)]

def dyadTest (k r : ℕ) : Bool :=
  let t := 3^(k+1)
  let P := t*2^(r+1)
  if P < 524288 then fastSum P t (r+1) != fastSum P 2 r + 2*fastMag P t else true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma dyad_finite : ∀ k : Fin 11, ∀ r : Fin 17, dyadTest k r = true := by
  decide +kernel

lemma dyad_small {k r : ℕ} (hl : 3^(k+1)*2^(r+1) < 524288) :
    subtotal (3^(k+1)*2^(r+1)) (3^(k+1)) (r+1) ≠
      subtotal (3^(k+1)*2^(r+1)) 2 r + 2*mag (3^(k+1)*2^(r+1)) (3^(k+1)) := by
  have hk : k < 11 := by
    by_contra! h
    have h' : 3^12*2^1 ≤ 3^(k+1)*2^(r+1) := by gcongr <;> omega
    omega
  have hr : r < 17 := by
    by_contra! h
    have h' : 3^1*2^18 ≤ 3^(k+1)*2^(r+1) := by gcongr <;> omega
    omega
  have hh : dyadTest k r = true := dyad_finite ⟨k,hk⟩ ⟨r,hr⟩
  simpa only [dyadTest,if_pos hl,bne_iff_ne,fastSum_eq,fastMag_eq] using hh

lemma dyad_high {t r : ℕ} (ht : 3 ≤ t) (h : 2^r < 2*t-1) :
    subtotal (t*2^(r+1)) t (r+1) ≠ subtotal (t*2^(r+1)) 2 r + 2*mag (t*2^(r+1)) t := by
  have he : t*2^(r+1) = 2*t*2^r := by ring
  have hcut := subtotal_cut (P := t*2^(r+1)) (v := t) (Nat.zero_le (r+1)) (by
    rw [pow_zero,mul_one,he]
    exact Nat.mul_lt_mul_of_pos_left h (by omega))
  have hpos : 0 < mag (t*2^(r+1)) 2 := by
    rw [mag_prod (by decide : 0 < 2) (show t*2^(r+1)=2*(t*2^r) by ring)]
    apply Nat.choose_pos
    exact show 0 < t*2^r from Nat.mul_pos (by omega) (by positivity)
  have h₀ := subtotal_base (P := t*2^(r+1)) (v := 2) (r := r)
  simp [subtotal] at hcut
  unfold subtotal at *
  omega

lemma dyad_middle {t s : ℕ} (ht : 3 ≤ t) (h : 2^s < t) (h' : t < 2^(s+1))
    (hl : 524288 ≤ t*2^(s+3)) :
    subtotal (t*2^(s+3)) t (s+3) ≠ subtotal (t*2^(s+3)) 2 (s+2) + 2*mag (t*2^(s+3)) t := by
  let x := 2^(s+1)
  let P := t*2^(s+3)
  have hu : x < 2*t := by dsimp [x];rw [pow_succ'];omega
  change t < x at h'
  have he : P = 4*t*x := by unfold P x;ring
  change 524288 ≤ P at hl
  have hx : 5 ≤ x := by nlinarith
  have hcut := subtotal_cut (P := P) (v := t) (by omega : 1 ≤ s+3) (by
    rw [he,show 2*(t*2^1)=4*t by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have hz : subtotal P t 1 = mag P t + mag P (2*t) := by
    rw [subtotal_tail];simp [subtotal]
  have h1 : mag P (2*t) = (2*x).choose (2*t-1) := mag_prod (by omega) (by rw [he];ring)
  have h2 : mag P x = U x (2*t) := mag_prod (by omega) (by rw [he];ring)
  have h3 := subtotal_ge (P := P) (v := 2) (by omega : s ≤ s+2)
  rw [← pow_succ'] at h3
  change mag P x ≤ _ at h3
  have h4 := middle_gap hx hu (by omega)
  change subtotal P t (s+3) ≠ subtotal P 2 (s+2) + 2*mag P t
  omega

lemma dyad_neq (k r : ℕ) :
    subtotal (3^(k+1)*2^(r+1)) (3^(k+1)) (r+1) ≠
      subtotal (3^(k+1)*2^(r+1)) 2 r + 2*mag (3^(k+1)*2^(r+1)) (3^(k+1)) := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : 3 ∣ 3^(k+1) := by rw [pow_succ'];exact dvd_mul_right _ _
  have hn : ∀ i : ℕ, 3^(k+1) ≠ 2^i :=
    fun i he => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (he ▸ h3))
  by_cases hl : 3^(k+1)*2^(r+1) < 524288
  · exact dyad_small hl
  push Not at hl
  match r with
  | 0 => exact dyad_high ht (by norm_num;omega)
  | 1 => exact dyad_high ht (by norm_num;omega)
  | s+2 =>
    rcases lt_or_gt_of_ne (hn s) with h | h
    · exact dyad_large ht h3 h hl
    rcases lt_or_gt_of_ne (hn (s+1)) with h' | h'
    · exact dyad_middle ht h h' hl
    · exact dyad_high ht (by rw [pow_succ'];omega)

def signedMag (P v : ℕ) : ℤ := F (P/v) v

lemma signed_even (P v : ℕ) (hv : 0 < v) :
    signedMag P (2*v) = -(mag P (2*v) : ℤ) := by
  have hh : Odd (2*v-1) := ⟨v-1,by omega⟩
  rw [signedMag,F,hh.neg_one_pow,neg_one_mul]
  rfl

lemma signed_total {P v : ℕ} (hv : Odd v) (r : ℕ) :
    (∑ i ∈ range (r+1+1), signedMag P (v*2^i)) =
      (mag P v : ℤ) - subtotal P (2*v) r := by
  have hv0 := hv.pos
  rw [sum_range_succ',pow_zero,mul_one,add_comm,sub_eq_add_neg]
  congr 1
  · exact F_odd _ hv
  rw [subtotal,Nat.cast_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [show v*2^(i+1)=2*(v*2^i) by ring, signed_even P _ (by positivity),mul_assoc]

lemma dyad_formula (k r : ℕ) :
    a (3^k*2^(r+1)) - 1 =
      (subtotal (3^(k+1)*2^(r+1)) (3^(k+1)) (r+1) : ℤ) -
      subtotal (3^(k+1)*2^(r+1)) 2 r - 2*mag (3^(k+1)*2^(r+1)) (3^(k+1)) := by
  let t := 3^(k+1)
  let P := t*2^(r+1)
  have ht : Odd t := (show Odd 3 by decide).pow
  have ht0 := ht.pos
  have he : a (3^k*2^(r+1)) =
      (∑ j ∈ range (r+1+1), signedMag P (1*2^j)) -
      (∑ j ∈ range (r+1+1), signedMag P (t*2^j)) := by
    rw [paired (by positivity) (fun hd => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)),
      Nat.sum_divisorsAntidiagonal (fun f g => B (t*g) f),
      Nat.sum_divisors_prime_pow Nat.prime_two,← sum_range_reflect (fun j => signedMag P (t*2^j)),
      ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have he' : P = 2^j*(t*2^(r+1-j)) := by
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hj']
    rw [Nat.pow_div hj' (by decide : 0 < 2),Nat.add_sub_cancel,one_mul,
      signedMag,signedMag,he',Nat.mul_div_cancel_left _ (by positivity),Nat.mul_div_cancel _ (by positivity)]
    rfl
  rw [he,signed_total (by decide : Odd 1),signed_total ht,mul_one,subtotal_tail]
  have hu : mag P 1 = 1 := by simp [mag]
  rw [hu]
  push_cast
  dsimp [P,t]
  ring

theorem cofactor_power_two (k r : ℕ) : a (3^k*2^(r+1)) ≠ 1 := by
  have h := dyad_formula k r
  have hh := dyad_neq k r
  omega

#print axioms cofactor_power_two
