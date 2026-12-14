import Chord
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def postNum (i : ℕ) := a (i+1) / g i
def heightAfter (i : ℕ) := denom i + 10 * postNum i
def heightBefore (i : ℕ) := heightAfter i + 10
def detGap (i j : ℕ) := postNum i * denom j - denom i * (postNum j + 1)

theorem denom_eq (i : ℕ) : X i = denom i * g i :=
  (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm

theorem g_positive (i : ℕ) : 0 < g i :=
  Nat.gcd_pos_of_pos_right _ (by unfold X;omega)

theorem denom_strict (i : ℕ) : 0 < denom i := by
  have he := denom_eq i
  by_contra! h
  rw [show denom i=0 by omega,zero_mul] at he
  unfold X at he;omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem reset_weight : g b = X b := by rw [g,h.start,Nat.gcd_zero_left]

theorem start_coordinates : denom b = 1 ∧ postNum b = 1 ∧ heightAfter b = 11 := by
  have hp : 0 < X b := by unfold X;omega
  simp [heightAfter,denom,postNum,h.reset_weight,reset h.pos h.start,Nat.div_self hp]

theorem post_eq {i : ℕ} (hi : b ≤ i) (hn : i < n) : a (i+1) = postNum i * g i := by
  apply (Nat.div_mul_cancel _).symm
  rcases eq_or_lt_of_le hi with rfl|hi
  · rw [reset h.pos h.start,h.reset_weight]
  · exact (Nat.dvd_add_iff_left (dvd_refl (g i))).mpr
      ((h.advance hi hn).symm ▸ (Nat.gcd_dvd_left (a i) (X i) : g i ∣ a i))

theorem pre_eq {i : ℕ} (hi : b < i) (hn : i < n) : a i = (postNum i+1) * g i := by
  rw [Nat.succ_mul,← h.post_eq hi.le hn,h.advance hi hn]

theorem candidate_pre {i : ℕ} (hi : b < i) (hn : i < n) : C i = heightBefore i * g i := by
  rw [C,h.pre_eq hi hn,denom_eq i,heightBefore,heightAfter]; ring

theorem candidate_post {i : ℕ} (hi : b ≤ i) (hn : i < n) :
    C (i+1) = heightAfter i * g i + 10 := by
  rw [C,h.post_eq hi hn,heightAfter,show X (i+1) = X i + 10 by unfold X;omega,denom_eq i]
  ring

end Cycle
end ZeroSpacing
#check Nat.gcd_pos_of_pos_right
#check ZeroSpacing.Cycle.shift_candidate
