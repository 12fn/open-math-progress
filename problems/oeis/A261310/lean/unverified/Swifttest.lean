import RatioSharp
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def swiftCut (b : ℕ) := 19 + (Nat.log 2 (X b)-222)/12
def swiftD (b : ℕ) := 2^(54 + (Nat.log 2 (X b)-222)/3)

theorem swift_multiplier {L : ℕ} (hl : 222 ≤ L) :
    2^(54+(L-222)/3) * (4*(L+1)) ≤ 2^(64+5*(L-222)/12) := by
  have hh : 4*(L+1) ≤ 2^(10+(L-222)/12) := by
    have hv := Nat.lt_two_pow_self (n:=(L-222)/12)
    rw [pow_add]
    omega
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Cycle.swift_split {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    swiftD b * (4*(Nat.log 2 (X b)+1)) ≤ K b n ∨
    X b ^ 4 * strongGap b n (swiftCut b) < strongVol b n (swiftCut b) := by
  have hl := h.log_lower hc
  by_cases hk : K b n ≤ 2^(64+5*(Nat.log 2 (X b)-222)/12)
  · right

    have hc25 := h.fast_card_sharp (s:=swiftCut b) (m:=5) hc hk (by omega)
      (by unfold swiftCut;omega) (by decide) (by unfold swiftCut;omega)
    have he : 4*(Nat.log 2 (X b)+1) ≤ 2*swiftCut b*(fast b n (swiftCut b)).card := by
      apply le_trans _ (Nat.mul_le_mul_left _ hc25)
      unfold swiftCut
      omega
    have ht : X b^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    have hx := ht.trans_le (Nat.pow_le_pow_right (by decide) he)
    have hu := prod_le_prod' (s:=fast b n (swiftCut b)) (fun i hi => (h.fast_jump hi).le)
    rw [prod_mul_distrib,prod_const,←pow_mul] at hu
    exact (Nat.mul_lt_mul_of_pos_right hx (strongGap_pos b n (swiftCut b))).trans_le hu
  · exact .inl ((swift_multiplier hl).trans (not_le.mp hk).le)

def swiftBound (b n : ℕ) :=
  (swiftD b+1)^K b n * strongVol b n (swiftCut b) ≤
    swiftD b ^ K b n * ((X b)^4 * strongGap b n (swiftCut b))

theorem Cycle.no_swift {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    ¬swiftBound b n := by
  have hp : 0 < swiftD b := by unfold swiftD;positivity
  have hg := strongGap_pos b n (swiftCut b)
  unfold swiftBound
  apply not_le.mpr
  rcases h.swift_split hc with hk|hk
  · have hu := ratio_block hp _ hk
    have ht : X b^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    rw [←mul_assoc,mul_comm (swiftD b ^ _)]
    exact (Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < swiftD b ^ K b n)).trans_le hu)
      hg).trans_le (Nat.mul_le_mul_left _ (h.strong_le _))
  · exact (Nat.mul_lt_mul_of_pos_left hk (by positivity : 0 < swiftD b ^ K b n)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

end ZeroSpacing


