import GapMass
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem ratio_bernoulli (w k : ℕ) : (w+k)*w^k ≤ w*(w+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    linarith only [Nat.mul_le_mul_right (w+1) ih,Nat.zero_le (k*w^k)]

theorem ratio_double {w : ℕ} (hw : 0 < w) : 2*w^w ≤ (w+1)^w := by
  apply Nat.le_of_mul_le_mul_left _ hw
  linarith only [ratio_bernoulli w w]

theorem ratio_block {w c : ℕ} (hw : 0 < w) (k : ℕ) (hc : w*k ≤ c) :
    2^k*w^c ≤ (w+1)^c := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [pow_add,pow_add,←mul_assoc,pow_mul,pow_mul,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (ratio_double hw) _) (Nat.pow_le_pow_left (by omega) _)

def loose (b n w : ℕ) :=
  (events b n).filter fun i => (w+1)*gapTime b n i ≤ w*g i

theorem Cycle.loose_card {b n w : ℕ} (h : Cycle b n) (hr : RatioFour b n) (hw : 0 < w) :
    (loose b n w).card < w*(4*(Nat.log 2 (X b)+1)) := by
  by_contra! hn
  have hf : (w+1)^(loose b n w).card ≤ (X b)^4*w^(loose b n w).card :=
    h.filtered_ratio hr _ (fun _ _ h => h)
  have hh := Nat.le_of_mul_le_mul_right ((ratio_block hw _ hn).trans hf) (by positivity)
  rw [mul_comm 4, pow_mul] at hh
  exact (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b))
    (by decide : 4 ≠ 0)).not_ge hh


def closePrime (b n w i : ℕ) : Prop :=
  (g i).Prime ∧ ∃ e : ℕ, gapTime b n i + e = g i ∧ (w+1)*e < g i ∧
    X (previousAt (events b n) b i) % g i = 10*e

theorem Cycle.close_prime {b n w i : ℕ} (h : Cycle b n) (hw : 10 ≤ w)
    (hi : i ∈ events b n) (hni : i ∉ loose b n w) : closePrime b n w i := by
  have hh : w*g i < (w+1)*gapTime b n i :=
    lt_of_not_ge fun he => hni (mem_filter.mpr ⟨hi,he⟩)
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have hq := (h.gap_control hi).1
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hq
  have hc : (w+1)*e < g i := by linarith only [hh,he,congrArg (w * ·) he]
  have he' : 10*e < g i := (Nat.mul_le_mul_right e (by omega : 10 ≤ w+1)).trans_lt hc
  refine ⟨?_,e,he.symm,hc,?_⟩
  · by_contra hn
    have hp := (Nat.minFac_prime hg.ne').one_lt
    have hd := (Nat.minFac_dvd (g i)).trans (jump_coords.mp (dvd_refl (g i))).2
    have hu := h.gap_window hl hr.le _ hp hd
    have hs := Nat.minFac_sq_le_self (by omega : 0 < g i) hn
    have h2 : 2*(g i).minFac ≤ g i :=
      (Nat.mul_le_mul_right _ (show 2 ≤ (g i).minFac from hp)).trans (by rw [←sq]; exact hs)
    omega
  · have hv : X (previousAt (events b n) b i)+10*g i = X i+10*e := by
      have := (previousAt_bound (events b n) hl).2
      unfold gapTime at he
      unfold X; omega
    have hd : g i ∣ X i := Nat.gcd_dvd_right _ _
    rw [←Nat.add_mul_mod_self_right _ 10 (g i),hv,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,
      zero_add,Nat.mod_mod,Nat.mod_eq_of_lt he']

end ZeroSpacing
#check Nat.add_mul_mod_self_right
