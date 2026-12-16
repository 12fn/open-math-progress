import J108
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem fourth_rank (H : ℕ) : order (H^4) ≤ rank H *4 := by
  have he := Nat.pow_le_pow_left (pow_rank H) 4
  rw [← pow_mul] at he
  exact (Nat.log_mono_right he).trans (Nat.log_pow (by decide : 1 < 2) _).le

theorem plenty : ∀ᶠ H : ℕ in atTop, order (H^4)^20 ≤ H := by
  filter_upwards [Triple.order_tends.eventually rank_small,eventually_gt_atTop 0] with H ht hp
  let s := rank (order H)
  have hs : rank H ≤ 2^s := Nat.lt_pow_succ_log_self (by decide : 1<2) (order H)
  have he : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have hh := rank_pos (order H)
  calc
    _ ≤ (2^s*2^2)^20 := Nat.pow_le_pow_left ((fourth_rank _).trans
      (Nat.mul_le_mul_right 4 hs)) _
    _ = 2^((s+2)*20) := by rw [← pow_add,← pow_mul]
    _ ≤ 2^order H := Nat.pow_le_pow_right (by decide)
      (by change 160*s^2 ≤ order H at ht; change 0 < s at hh;omega)
    _ ≤ _ := Nat.pow_log_le_self 2 hp.ne'

def width (X : ℕ) := (order X+1)^2
def segment (X : ℕ) := width X^4

theorem width_tends : Tendsto width atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [Triple.order_tends.eventually (eventually_ge_atTop a)] with n hn
  exact (hn.trans (Nat.le_succ _)).trans (Nat.le_self_pow (by decide) _)

theorem segment_tends : Tendsto segment atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [width_tends.eventually (eventually_ge_atTop a)] with n hn
  exact hn.trans (Nat.le_self_pow (by decide) _)

theorem slack :
    ∀ᶠ X : ℕ in atTop, 5*segment X ≤ X ∧ 4*segment X ≤ 2^(order X/160) := by
  filter_upwards [Triple.order_tends.eventually rank_small,
    (Triple.order_tends.comp Triple.order_tends).eventually (eventually_ge_atTop 10),
    eventually_gt_atTop 0] with X hs hl hx
  let s := rank (order X)
  have ht : order X+1 ≤ 2^s := Nat.lt_pow_succ_log_self (by decide : 1<2) (order X)
  have hm : 3+8*s ≤ order X/160 := by
    have hp : 10 ≤ s := hl.trans (Nat.le_succ _)
    change 160*s^2 ≤ order X at hs
    have hh := Nat.mul_le_mul_right s hp
    rw [sq] at hs
    omega
  have he : 5*segment X ≤ 2^(order X/160) := by
    calc
      _ ≤ 2^3*((2^s)^2)^4 := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left ht _) _)
      _ = 2^(3+8*s) := by rw [← pow_mul,← pow_mul,← pow_add];congr 1;omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hm
  exact ⟨he.trans ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)).trans
    (Nat.pow_log_le_self 2 hx.ne')),by omega⟩

end
end A239428.Thin
