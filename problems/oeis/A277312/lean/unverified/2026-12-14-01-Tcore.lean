import Sregular
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def prevCount (R p k : ℕ) :=
  let h := k-p
  (packetHits R (p-1) (h,k.totient/h,k.primeFactors.card,k*peers R/h)).card

def HistoryTest (R p k : ℕ) :=
  let L := Real.log (Real.log p)
  p < k ∧ k < 2*p ∧ Squarefree k ∧ Spaced R k ∧
    |(Real.log p - Real.log (k-p:ℕ)) - L*Real.log L| ≤ 1/10*L*Real.log L ∧
    2/5*L^2 ≤ ((k-p).primeFactors.card:ℝ) ∧
    |Real.log ((prevCount R p k:ℝ)+1) - entropyLevel L/2| ≤ 1/10*entropyLevel L

def RowTest (R p : ℕ) :=
  LineSeparation R p ∧
    (∀ k < p^2, k - carmichael k = p → ∀ l < p^2, l - carmichael l = p →
      k ≠ l → WeakOverlap R p k l) ∧
    ∃ k ∈ sqList p, HistoryTest R p k

theorem history_test_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → HistoryTest R p k := by
  apply (spaced_regular.and ((gap_normal (ε:=1/10) (by norm_num)).and
    ((gap_many_primes (ε:=1/10) (by norm_num)).and
      (cohort_normal (ε:=1/10) (by norm_num))))).imp
  filter_upwards [eventually_ge_atTop 1] with R hr p hp he h k hk hw
  have h2 := (level_ge R).trans_lt (scale_prime he hr)
  obtain ⟨hlt,ho,hs,hn⟩ := witness_shape hp h2.ne' hk hw
  have ht := two_lam_lt (by omega) ho hs hn
  have heq : prevCount R p k = (cohort R p k).card := by
    unfold prevCount
    rw [show k-p = carmichael k by omega]
    rfl
  refine ⟨hlt,by omega,hs,h.1 k hk hw,h.2.1 k hk hw,?_,?_⟩
  · rw [show (2:ℝ)/5 = 1/2-1/10 by norm_num]
    exact h.2.2.1 k hk hw
  · rw [heq]
    exact h.2.2.2 k hk hw

lemma rowTest_of_finite (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    Regular RowTest := by
  obtain ⟨N,hN⟩ := witness_if_finite hf
  apply (lines_regular.and (shared_regular.and history_test_regular)).imp
  filter_upwards [eventually_ge_atTop 1,level_tendsto.eventually (eventually_ge_atTop N)]
    with R hr hn p hp hs hh
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨k,hk,he⟩ := hN p (hn.trans_lt (scale_prime hs hr)) hp
  exact ⟨hh.1,hh.2.1,k,sqList_complete hp h2 hk he,hh.2.2 k hk he⟩
#print axioms rowTest_of_finite
end OMA.A277312
