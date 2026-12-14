
end Cycle

def L (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => L b t + if B b < g t then 1 else 0

def G (b n : ℕ) := L b n - L b (b+1)

theorem mono_L (b : ℕ) : Monotone (L b) :=
  monotone_nat_of_le_succ (fun t => by rw [L]; omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem count_big {t : ℕ} (lo : b+1 ≤ t) (hi : t ≤ n) :
    H t ≤ 2^(G b t) * (10 + 11*(t-(b+1)) + K b t * B b) := by
  induction t, lo using Nat.le_induction with
  | base =>
    rw [H, reset h.pos h.start]
    simp [G, K, X]; omega
  | succ t ht ih =>
    specialize ih (by omega)
    have hs := h.hstep ht hi
    have hg := h.pos_g ht hi
    have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    have hpow : 1 ≤ 2^G b t := Nat.one_le_pow _ _ (by decide)
    have hG : G b (t+1) = G b t + if B b < g t then 1 else 0 := by
      have := mono_L b ht
      rw [G, G, L]
      split <;> omega
    have hK : K b (t+1) = K b t + if 1 < g t then 1 else 0 := by
      have := jmono ht
      rw [K, K, J]
      split <;> omega
    rw [hG, hK, hs.1, show t+1-(b+1) = t-(b+1)+1 by omega]
    by_cases hbig : B b < g t
    · rw [if_pos hbig, if_pos (by omega : 1 < g t), pow_succ]
      nlinarith only [ih, hs.2, hpow, Nat.zero_le (2^G b t * B b)]
    rw [if_neg hbig, Nat.add_zero (G b t)]
    split
    · nlinarith only [ih, hpow, le_of_not_gt hbig, Nat.mul_le_mul_right (B b) hpow]
    · rename_i hu
      rw [Nat.add_zero (K b t)]
      nlinarith only [ih, hpow, le_of_not_gt hu]

theorem no_big {t : ℕ} (lo : b+1 ≤ t) (hi : t ≤ n) (hz : G b t = 0) :
    X b ≤ a t + (t-(b+1)) + K b t * B b := by
  induction t, lo using Nat.le_induction with
  | base => rw [reset h.pos h.start]; omega
  | succ t ht ih =>
    have hl := mono_L b ht
    have ht' := mono_L b (show b+1 ≤ t+1 by omega)
    unfold G at hz
    rw [L] at hz
    have hs := h.advance ht hi
    have hB : g t ≤ B b := by split at hz <;> omega
    rw [if_neg (not_lt.mpr hB)] at hz
    specialize ih (by omega) (by unfold G; omega)
    have hK : K b (t+1) = K b t + if 1 < g t then 1 else 0 := by
      have := jmono ht
      rw [K, K, J]
      split <;> omega
    rw [hK, Nat.add_mul]
    split
    · rw [one_mul]; omega
    · rw [zero_mul]; omega

theorem oversized (hcomp : ¬ (X n).Prime) :
    X b ≤ 2^G b n * (12*K b n+21) * B b ∧
      (G b n = 0 → X b ≤ (2*K b n+1)*B b) := by
  have ht : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hcomp
  have hb : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  constructor
  · have hh := h.count_big h.lt le_rfl
    have hx : X b ≤ H n := by
      rw [H, h.stop]
      have := h.lt
      unfold X
      omega
    rw [Nat.mul_assoc]
    exact (hx.trans hh).trans (Nat.mul_le_mul_left _ (by nlinarith only [ht,hb]))
  · intro hz
    have hh := h.no_big h.lt le_rfl hz
    rw [h.stop] at hh
    nlinarith only [ht,hh]

theorem dichotomy (hbig : 68514318644421639919854954486730290349 ≤ X b)
    (hcomp : ¬ (X n).Prime) :
    (1000000000 < K b n ∨ 28 ≤ G b n) ∧
      (G b n = 0 → 1200000000000000000 ≤ K b n) := by
  let W : ℕ := 2400000000000000000
  have hw : W * B b ≤ X b := by
    have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
    have ht : W * W * (11 * X b + 10) ≤ X b * X b := by
      unfold W
      nlinarith only [hbig, Nat.mul_le_mul_right (X b) hbig]
    have hu := (Nat.mul_le_mul_left (W*W) hs).trans ht
    nlinarith only [hu]
  have hb : 0 < B b := Nat.le_sqrt.mpr (by omega)
  obtain ⟨h1,h2⟩ := h.oversized hcomp
  constructor
  · by_contra! hsmall
    have hu := Nat.le_of_mul_le_mul_right (hw.trans h1) hb
    have hh := Nat.mul_le_mul
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show G b n ≤ 27 by omega))
      (show 12*K b n+21 ≤ 12*1000000000+21 by omega)
    have hh' := hu.trans hh
    exact (by decide +kernel : ¬ W ≤ 2^27*(12*1000000000+21)) hh'
  · intro hg
    have := Nat.le_of_mul_le_mul_right (hw.trans (h2 hg)) hb
    unfold W at this
    omega

end Cycle
