import J76
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

open Translates (rank pow_rank rank_pos)

def size (l : ℕ) := 2^(2*order l)
def length (l M : ℕ) := 400*(rank l)^2*M

variable {l : ℕ}

theorem parameters (hm : 0 < M) (hl : length l M ≤ l) :
    M ≤ l ∧ 12+5*rank l ≤ l := by
  have ht := rank_pos l
  have h₁ := Nat.le_mul_of_pos_right (400*(rank l)^2) hm
  have h₂ : rank l ≤ rank l ^ 2 := Nat.le_self_pow (by decide) _
  have h₃ := Nat.le_mul_of_pos_left M (show 0 < 400*(rank l)^2 by positivity)
  unfold length at hl
  omega

theorem target_threshold (hm : 0 < M) (hl : length l M ≤ l) :
    4096*l^4*M ≤ 2^l := by
  have ht := parameters hm hl
  calc
    _ ≤ 2^12*l^4*l := Nat.mul_le_mul_left _ ht.1
    _ = 2^12*l^5 := by ring
    _ ≤ 2^12*(2^rank l)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank l) _)
    _ = 2^(12+5*rank l) := by rw [← pow_mul,← pow_add,mul_comm (rank l)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ht.2

theorem size_bounds (hl : 4096 ≤ l) (hm : 0 < M) (hc : length l M ≤ l) :
    2^23 ≤ size l ∧ l ≤ size l ∧ (l/80)^2 ≤ size l ∧ size l ∣ 2^l ∧
    100*(order (size l)+2)^2*M ≤ length l M := by
  have ht : 12 ≤ order l := Nat.le_log_of_pow_le (by decide) hl
  have hu := (parameters hm hc).2
  unfold rank at hu
  have he : size l = (2^(order l))^2 := by
    rw [size,mul_comm, pow_mul]
  have hv := Nat.lt_pow_succ_log_self (by decide : 1 < 2) l
  change l < 2^(order l+1) at hv
  rw [pow_succ] at hv
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega : 23 ≤ 2*order l),?_,?_,
    pow_dvd_pow _ (by omega : 2*order l ≤ l),?_⟩
  · exact (pow_rank l).trans (Nat.pow_le_pow_right (by decide)
      (by unfold rank;omega : rank l ≤ 2*order l))
  · rw [he]
    exact Nat.pow_le_pow_left (by omega) _
  · rw [show order (size l) = 2*order l from Nat.log_pow (by decide : 1 < 2) _]
    unfold length rank
    exact le_of_eq (by ring)

end
end A239428.Partial
