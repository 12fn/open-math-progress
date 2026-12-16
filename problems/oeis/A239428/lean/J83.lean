import J82
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def exponent (X M : ℕ) := 200+4*(order M+order (order X))

theorem exp_lower (M X : ℕ) :
    2^132*(exponent X M+2)^2*M*(order X)^2 ≤ 2^exponent X M := by
  let u := order M+order (order X)
  have hs : exponent X M+2 ≤ 2^(8+u) := by
    have : u+1 ≤ 2^u := Nat.lt_two_pow_self
    rw [pow_add]
    change 200+4*u+2 ≤ 256*2^u
    omega
  have hm : M ≤ 2^(order M+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  have hx : order X ≤ 2^(order (order X)+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  calc
    _ ≤ 2^132*(2^(8+u))^2*2^(order M+1)*(2^(order (order X)+1))^2 := by gcongr
    _ = 2^(132+(8+u)*2+(order M+1)+(order (order X)+1)*2) := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold exponent u;omega)

def scale (X M : ℕ) := min (order X-1) (exponent X M)

theorem exp_at_scale (hx : 24 ≤ order X)
    (hm : 2^134*(order X+1)^4*M ≤ X) :
    2^132*(scale X M+2)^2*M*(order X)^2 ≤ 2^scale X M := by
  unfold scale
  rcases le_total (exponent X M) (order X-1) with he|he
  · rw [min_eq_right he]
    exact exp_lower M X
  rw [min_eq_left he,show order X-1+2=order X+1 by omega]
  have ht : X < 2^(order X+1) := Nat.lt_pow_succ_log_self (by decide) _
  apply le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ ≤ 4*(2^132*(order X+1)^2*M*(order X+1)^2) := by gcongr;omega
    _ = 2^134*(order X+1)^4*M := by ring
    _ ≤ X := hm
    _ ≤ 2^(order X+1) := ht.le
    _ = _ := by rw [show order X+1=2+(order X-1) by omega,pow_add]; rfl

end
end A239428.Partial
