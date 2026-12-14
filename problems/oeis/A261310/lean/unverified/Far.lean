import Spectrum
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def farSet (H : ℕ) := (smallSet H).filter fun p => 11 < p
def farWeight (p : ℕ) := (100000+p-1)/p

theorem farSet_next (n : ℕ) :
    farSet (n+1) = if 11 < n+1 ∧ (n+1).Prime ∧ (n+1).Coprime 10
      then insert (n+1) (farSet n) else farSet n := by
  unfold farSet
  rw [smallSet_next]
  by_cases h : (n+1).Prime ∧ (n+1).Coprime 10
  · rw [if_pos h,filter_insert]
    by_cases hp : 11 < n+1
    · rw [if_pos hp,if_pos ⟨hp,h⟩]
    · rw [if_neg hp,if_neg (fun hh => hp hh.1)]
  · simp [h]

def farVec : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let p := 2*n+3
    let v := farVec n
    if 11 < p ∧ cutPrime p ∧ p.Coprime 10 then
      (v.1+1,farWeight p + v.2)
    else v

theorem farVec_ok (n : ℕ) :
    farVec n = ((farSet (2*n+1)).card,∑ p ∈ farSet (2*n+1), farWeight p) := by
  induction n with
  | zero => simp [farVec,farSet,smallSet_one]
  | succ n ih =>
    have he : farSet (2*n+2) = farSet (2*n+1) := by unfold farSet;rw [smallSet_even]
    rw [show 2*n.succ+1=2*n+2+1 by omega,farSet_next,he,farVec]
    rw [ih,show 2*n+3=2*n+2+1 by omega]
    simp only [cutPrime_ok]
    split
    · have hn : 2*n+2+1 ∉ farSet (2*n+1) := by rw [farSet,mem_filter,smallSet_mem];omega
      rw [card_insert_of_notMem hn,sum_insert hn]
    · rfl

theorem core_data : sieveD (smallSet 11) = 231 ∧ sieveA (smallSet 11) = 120 ∧
    (smallSet 11).card = 3 := by
  have hh := (sieveVec_correct 5).symm.trans (show sieveVec 5 = (231,120,3) by decide +kernel)
  exact Prod.mk.inj hh |>.imp_right (fun h => Prod.mk.inj h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem far_data : (farSet 1024).card = 167 ∧ (∑ p ∈ farSet 1024, farWeight p) = 93574 := by
  have hh := (farVec_ok 511).symm.trans (show farVec 511 = (167,93574) by decide +kernel)
  have he : farSet 1024 = farSet (2*511+1) := by unfold farSet;exact congrArg (Finset.filter (fun p => 11 < p)) (smallSet_even 511)
  rw [he]
  exact Prod.mk.inj hh

end ZeroSpacing
