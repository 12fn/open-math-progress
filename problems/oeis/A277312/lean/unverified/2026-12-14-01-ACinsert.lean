import ABgoal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma Cyclic.insert_min {q k : ℕ} (hc : Cyclic k) (hq : q.Prime)
    (hs : ∀ r ∈ k.primeFactors, q < r) (hd : ¬q ∣ carmichael k) :
    Cyclic (q*k) := by
  have hco : q.Coprime k := hq.coprime_iff_not_dvd.mpr fun h =>
    lt_irrefl q (hs q (Nat.mem_primeFactors.mpr ⟨hq,h,hc.sq.ne_zero⟩))
  have hsmall {r : ℕ} (h : q ≤ r) : ¬r ∣ carmichael q := fun h' =>
    (lam_lt hq.one_lt).not_ge (h.trans (Nat.le_of_dvd (lam_pos hq.pos) h'))
  refine ⟨(Nat.squarefree_mul hco).mpr ⟨hq.prime.squarefree,hc.sq⟩,?_⟩
  rw [carmichael_mul hco]
  apply Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul ..)
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  refine ⟨⟨hq.coprime_iff_not_dvd.mpr (hsmall le_rfl),hq.coprime_iff_not_dvd.mpr hd⟩,
    Nat.coprime_of_dvd ?_,hc.cop⟩
  exact fun r hr hrk => hsmall (hs r (Nat.mem_primeFactors.mpr ⟨hr,hrk,hc.sq.ne_zero⟩)).le
#print axioms Cyclic.insert_min

end OMA.A277312
