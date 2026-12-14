import TzDyadic
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tu_down {p U Q : ℕ} (hq : 0<Q) (hp : 256*Q≤p)
    (h : p+1<U) (hd : 2*(U+1-p)<5*Q) :
    4*U.choose (p+1-1) < U.choose (p-1) := by
  have hh := Nat.choose_succ_right_eq U (p-1)
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at hh
  rw [Nat.add_sub_cancel]
  apply (Nat.mul_lt_mul_right (show 0<U-(p-1) by omega)).mp
  rw [←hh,mul_assoc]
  nlinarith [Nat.mul_lt_mul_of_pos_left (by omega : 4*(U-(p-1)) < p)
    (Nat.choose_pos (by omega : p≤U))]

lemma tu_up {p U Q : ℕ} (_hq : 0<Q) (hp : 256*Q≤p)
    (h : U<p) (hd : 2*(p+1-U)<5*Q) :
    16*p.choose (U-1) < (p+1).choose (U-1) := by
  have hh := Nat.choose_mul_succ_eq p (U-1)
  apply (Nat.mul_lt_mul_right (show 0<p+1-(U-1) by omega)).mp
  rw [←hh]
  nlinarith [Nat.mul_lt_mul_of_pos_left (by omega : 16*(p+1-(U-1)) < p+1)
    (Nat.choose_pos (by omega : U-1≤p))]

lemma tu_other {p Q b : ℕ} (hq : 0<Q) (hp : 256*Q≤p) (hb : 0<b) :
    (b*(p+1)).choose (Q-1) ≤ 4*(b*p).choose (Q-1) := by
  have h1 := Nat.le_mul_of_pos_left p hb
  apply binom_compare (by omega) (Nat.mul_le_mul_left _ (by omega))
  rw [mul_add,mul_one,Nat.add_sub_cancel_left]
  have h2 := Nat.mul_le_mul_left b hp
  have h3 := Nat.sub_add_cancel (show Q-1≤b*p by omega)
  nlinarith [Nat.mul_le_mul_left b (Nat.sub_le Q 1)]

structure TuNear (p U Q : ℕ) : Prop where
  size : 256*Q≤p
  gap : 2*(max U p+1-min U p)<5*Q
  lo : (U/Q*p).choose (Q-1) ≤ 2*(max U p).choose (min U p-1)
  hi : (max U p).choose (min U p-1) ≤ 2*(U/Q*p).choose (Q-1)

lemma tu_unique {p q U Q : ℕ} (hq : 0<Q) (hu : Q≤U)
    (ha : TuNear p U Q) (hb : TuNear q U Q) (hpq : p<q)
    (hs : q<U ∨ U<p) : False := by
  have h0 := ha.size
  have h1 := ha.lo
  have h2 := ha.hi
  have h3 := hb.lo
  have h4 := hb.hi
  have h5 := ha.gap
  have h6 := hb.gap
  have h7 := Nat.div_pos hu hq
  rcases hs with hl|hl
  · rw [min_eq_right (hpq.trans hl).le,max_eq_left (hpq.trans hl).le] at h2 h5
    rw [min_eq_right hl.le,max_eq_left hl.le] at h3
    have hm : ∀ i, p < i → i<U → 4*U.choose (i-1)<U.choose (p-1) := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun h => tu_down hq h0 h h5
      | succ i hi ih =>
        intro h
        have ha := tu_down hq (show 256*Q ≤ i by omega) h (by omega)
        have hb := ih (by omega)
        omega
    have := Nat.choose_le_choose (Q-1) (Nat.mul_le_mul_left (U/Q) hpq.le)
    have := hm q hpq hl
    omega
  rw [min_eq_left hl.le,max_eq_right hl.le] at h1
  rw [min_eq_left (hl.trans hpq).le,max_eq_right (hl.trans hpq).le] at h4 h6
  have hm : ∀ i, p < i → i≤q → 2*(U/Q*i).choose (Q-1) < i.choose (U-1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro h
      have := tu_up hq h0 hl (by omega)
      have := tu_other hq h0 h7
      rw [Nat.succ_eq_add_one]
      omega
    | succ i hi ih =>
      intro h
      have h8 : 256*Q ≤ i := by omega
      have := tu_up hq h8 (by omega : U < i) (by omega)
      have := tu_other hq h8 h7
      have := ih (by omega)
      omega
  exact h4.not_gt (hm q hpq le_rfl)
