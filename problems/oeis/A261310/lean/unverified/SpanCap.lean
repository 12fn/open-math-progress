import SpanSupport
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem span_remove {b D w : ℕ} (hd : 1 ≤ D) (hb : B b ^ 2 ≤ 12 * X b)
    (he : X b < 2^(12*w+12)*D*(B b+D^(w+1))) :
    X b < 2^(24*w+30) * D^(w+2) := by
  rcases le_total (B b) (D^(w+1)) with hu|hu
  · calc
      _ < 2^(12*w+12)*D*(D^(w+1)+D^(w+1)) :=
        he.trans_le (Nat.mul_le_mul_left _ (by omega))
      _ = 2^(12*w+13)*D^(w+2) := by
        rw [pow_succ 2 (12*w+12),pow_succ D (w+1)];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : X b < 2^(12*w+13)*D*B b := by
    apply he.trans_le
    rw [pow_succ 2 (12*w+12)]
    linarith only [Nat.mul_le_mul_left (2^(12*w+12)*D) hu]
  apply Nat.lt_of_mul_lt_mul_right (a:=X b)
  calc
    X b * X b = X b ^ 2 := (sq _).symm
    _ < (2^(12*w+13)*D*B b)^2 := Nat.pow_lt_pow_left hs (by decide)
    _ = 2^((12*w+13)*2)*D^2*B b^2 := by rw [mul_pow,mul_pow,←pow_mul]
    _ ≤ 2^((12*w+13)*2)*D^(w+2)*(2^4*X b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by omega)))
        (hb.trans (Nat.mul_le_mul_right _ (by decide)))
    _ = 2^(24*w+30)*D^(w+2)*X b := by
      rw [show 24*w+30=(12*w+13)*2+4 by ring,pow_add 2 _ 4];ring


namespace Cycle
variable {b n D w : ℕ} (h : Cycle b n)
include h

theorem span_ceiling (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D))
    (hd : 1 ≤ D) (hw : 1 ≤ w) (hb : (bases b n).card ≤ w^2) :
    X b < 2^(24*w+30)*D^(w+2) := by
  have hB : B b ^ 2 ≤ 12 * X b := by
    have := h.pos
    rw [sq];apply (Nat.sqrt_le _).trans
    unfold X;omega
  apply span_remove hd hB
  apply (h.span_drop hs hd hw hb).trans_le
  let R := 2^(2*w+1)*D
  have hk : K b n ≤ R := count_pow_span h.lt hs hd hb
  have ht : T b n ≤ (R+R)*B b := by
    have := h.jumps467 hc
    exact (h.time_bound hc).trans (Nat.mul_le_mul_right _ (by omega))
  have hu : 20 ≤ R*B b := by
    have := h.jumps467 hc
    exact (show 20 ≤ B b by have := h.many_units_scale hc;omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hh : 20+11*T b n+K b n*D^(w+1) ≤ 32 * R * (B b+D^(w+1)) := by
    linarith only [ht,hu,Nat.mul_le_mul_right (D^(w+1)) hk,Nat.zero_le (R*D^(w+1))]
  apply (Nat.mul_le_mul_left (2^(10*w+6)) hh).trans
  unfold R
  rw [show 12*w+12=(10*w+6)+(2*w+1)+5 by omega,pow_add 2 ((10*w+6)+(2*w+1)) 5,pow_add 2 (10*w+6)]
  exact le_of_eq (by ring)

theorem prime_recurrence (hc : ¬(X n).Prime)
    (hd : 1 ≤ D) (hw : 1 ≤ w) (hb : (bases b n).card ≤ w^2)
    (hl : 2^(24*w+30)*D^(w+2) ≤ X b) :
    ∃ p ∈ bases b n, ∃ i ∈ events b n, ∃ j ∈ events b n,
      p ∣ g i ∧ p ∣ g j ∧ i+D < j := by
  by_contra! hn
  exact hl.not_gt (h.span_ceiling hc hn hd hw hb)

end Cycle
end ZeroSpacing
