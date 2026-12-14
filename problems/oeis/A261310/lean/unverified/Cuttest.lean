import Asym
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def cutPrime (p : ℕ) : Bool :=
  if 34 < p ∧ p ≤ 1200 then decide (p.gcd (Nat.factorial 34) = 1)
  else decide p.Prime

theorem cutPrime_ok (p : ℕ) : cutPrime p = true ↔ p.Prime := by
  unfold cutPrime
  split
  · rename_i h
    rw [decide_eq_true_eq]
    change p.Coprime _ ↔ _
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hp := Nat.minFac_prime (by omega : p ≠ 1)
      have hl : p.minFac ≤ 34 := by nlinarith [h.2]
      exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.minFac_dvd p)))
        (hp.dvd_factorial.mpr hl)
    · exact fun hp => hp.coprime_factorial_of_lt h.1
  · rw [decide_eq_true_eq]


def sieveVec : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,0)
  | k+1 =>
    let p := 2*k+3
    let w := sieveVec k
    if cutPrime p ∧ p.Coprime 10 then
      (p*w.1,(p-1)*w.2.1,w.2.2+1)
    else w

def cutTest (n k r c : ℕ) : Bool :=
  let v := sieveVec n
  decide (r*v.1 ≤ k*v.2.1 ∧ v.2.2 = c)


theorem sieveVec_correct (n : ℕ) :
    sieveVec n = (sieveD (smallSet (2*n+1)),sieveA (smallSet (2*n+1)),(smallSet (2*n+1)).card) := by
  induction n with
  | zero => simp [sieveVec,sieveD,sieveA,smallSet_one]
  | succ n ih =>
    rw [show 2*n.succ+1=2*n+2+1 by omega,smallSet_next,smallSet_even,sieveVec]
    rw [ih,show 2*n+3 = 2*n+2+1 by omega]
    simp only [cutPrime_ok]
    split
    · have hn : 2*n+2+1 ∉ smallSet (2*n+1) := by rw [smallSet_mem];omega
      rw [card_insert_of_notMem hn]
      unfold sieveD sieveA
      rw [prod_insert hn,prod_insert hn]
    · rfl

theorem cutTest_ok {n k r c : ℕ} (h : cutTest n k r c = true) :
    r*sieveD (smallSet (2*n+1)) ≤ k*sieveA (smallSet (2*n+1)) ∧
    (smallSet (2*n+1)).card = c := by
  simp only [cutTest,sieveVec_correct,decide_eq_true_eq] at h
  exact h



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem cut_small : 82*sieveD (smallSet 343) ≤ 343*sieveA (smallSet 343) ∧
    (smallSet 343).card = 66 :=
  cutTest_ok (n:=171) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem cut_large : 169*sieveD (smallSet 1200) ≤ 857*sieveA (smallSet 1200) ∧
    (smallSet 1200).card = 194 := by
  rw [show 1200 = 2*599+2 by decide,smallSet_even]
  exact cutTest_ok (n:=599) (by decide +kernel)

end ZeroSpacing

