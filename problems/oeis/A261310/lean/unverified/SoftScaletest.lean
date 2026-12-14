import SoftDrop
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {A W b n d k j v : ℕ}

def softTarget (L : ℕ) := 4*(L+1)

theorem soft_exists (L : ℕ) : ∃ v, 1710+150*softTarget L < sqTotal v := by
  exact ⟨1710+150*softTarget L+1,by
    apply lt_of_lt_of_le (Nat.lt_succ_self _)
    unfold sqTotal
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

def softIndex (L : ℕ) := Nat.find (soft_exists L)
def softBits (L : ℕ) := Nat.log 2 (softTarget L)+1
def softExp (L : ℕ) := L-(softIndex L+13+softBits L)
def softScale (b : ℕ) := 2^(softExp (Nat.log 2 (X b)))

theorem softIndex_bound {L : ℕ} (hl : 222 ≤ L) :
    softIndex L ≤ 42+(L-222)/16 := by
  apply Nat.find_min'
  let t := (L-222)/16
  have h : L ≤ 237 + 16*t := by unfold t;omega
  change 1710+150*softTarget L < sqTotal (42+t)
  unfold softTarget sqTotal
  linarith only [h,Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

theorem softBits_bound {L : ℕ} (hl : 222 ≤ L) :
    softBits L ≤ 10+(L-222)/16 := by
  have hh : softTarget L < 2^(10+(L-222)/16) := by
    rw [pow_add]
    have := Nat.lt_two_pow_self (n:=(L-222)/16)
    unfold softTarget;omega
  unfold softBits
  exact Nat.log_lt_of_lt_pow (by unfold softTarget;omega) hh

theorem softExp_bound {L : ℕ} (hl : 222 ≤ L) :
    L+5 ≤ 2*softExp L ∧ 157 ≤ softExp L ∧
    softIndex L+13+softBits L+softExp L = L := by
  have := softIndex_bound hl
  have := softBits_bound hl
  unfold softExp
  omega

theorem scale_cap (b : ℕ) (hl : 222 ≤ Nat.log 2 (X b)) :
    2^(softIndex (Nat.log 2 (X b))+13) *
      (softTarget (Nat.log 2 (X b))*softScale b) ≤ X b := by
  let L := Nat.log 2 (X b)
  have hh : softTarget L < 2^softBits L := Nat.lt_pow_succ_log_self (by decide) _
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh.le)) ?_
  unfold softScale
  rw [←pow_add,←pow_add,←add_assoc]
  change 2^(softIndex L+13+softBits L+softExp L) ≤ X b
  rw [(softExp_bound hl).2.2]
  exact Nat.pow_log_le_self 2 (by unfold X;omega)


theorem scale_root (b : ℕ) (hl : 222 ≤ Nat.log 2 (X b)) : B b ≤ softScale b := by
  have hb : B b * B b ≤ 12*X b := by
    apply (Nat.sqrt_le _).trans
    have hp : 2^222 ≤ X b := (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans (Nat.pow_log_le_self 2 (by unfold X;omega))
    omega
  have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (softExp_bound hl).1
  rw [pow_add 2 _ 5,mul_comm 2 (softExp _),pow_mul] at he
  rw [pow_succ] at hx
  by_contra! hn
  have ht := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
  unfold softScale at ht
  rw [sq (B b)] at ht
  omega

def softBound (b n : ℕ) :=
  softProduct b n (softScale b) ≤ X b ^ 4 * softScale b ^ K b n

theorem Cycle.no_soft (h : Cycle b n) (hc : ¬(X n).Prime) : ¬softBound b n := by
  have hl := h.log_lower hc
  apply mt _ (h.soft_impossible hc (scale_root _ hl) (by unfold softTarget;omega)
    (scale_cap b hl) (Nat.find_spec (soft_exists _)))
  intro hs
  unfold softLimit
  rw [card_events h.lt]
  apply le_trans hs
  apply Nat.mul_le_mul_right
  rw [softTarget,mul_comm 4,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le _

theorem of_soft (hf : ∀ b n, NarrowCycle b n → softBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_narrow
  intro b n hr _
  exact of_not_not fun hn => hr.chain.no_soft hn (hf b n hr)

end ZeroSpacing


