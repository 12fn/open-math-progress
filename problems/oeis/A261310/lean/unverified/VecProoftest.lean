import Asym
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def sieveVec : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,0)
  | k+1 =>
    let p := 2*k+3
    let w := sieveVec k
    if p.Prime ∧ p.Coprime 10 then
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


#check Nat.Prime.dvd_factorial
#check Nat.Prime.coprime_iff_not_dvd
#check Nat.dvd_factorial
#check Nat.Prime.coprime_factorial_of_lt
#print Nat.decidablePrime
#print sieveVec
