import ThreePass
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k : ℕ}

def turnSign (i j k : ℕ) :=
  hQuot j*xInc i j*hSlack j k ≤ (hQuot j+1)*xInc j k*hSlack i j

def turnLeft (i j k : ℕ) :=
  (hQuot i+1)*hQuot k*hQuot j*xInc i j*hSlack j k
def turnRight (i j k : ℕ) :=
  (hQuot i+1)*hQuot k*(hQuot j+1)*xInc j k*hSlack i j +
    hSlack i j*hSlack j k*(hQuot k*detGap i j+(hQuot i+1)*detGap j k)

namespace Cycle
variable (h : Cycle b n)
include h

theorem third_order (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n) :
    hQuot j*hQuot k*hSlack j k*detGap i j*g j + turnLeft i j k =
      (hQuot j+1)*(hQuot i+1)*hSlack i j*detGap j k*g j + turnRight i j k := by
  have hj := hi.trans hij
  have h1 := h.hQuot_step hi hij (hjk.trans hn).le
  have h2 := h.hQuot_step hj hjk hn.le
  have h3 := (h.det_slack hi hij (hjk.trans hn)).1
  have h4 := (h.det_slack hj hjk hn).2
  unfold turnLeft turnRight
  rw [←add_assoc]
  exact Passage.eliminate h1 h2.symm h3 h4

theorem turn_congruence (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n) :
    turnLeft i j k ≡ turnRight i j k [MOD g j] := by
  have hu := congrArg (· % g j) (h.third_order hi hij hjk hn)
  unfold Nat.ModEq
  simpa only [Nat.mul_add_mod_self_right] using hu

theorem turn_bound (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hs : turnSign i j k) : g j + turnLeft i j k ≤ turnRight i j k := by
  have hu := h.third_order hi hij hjk hn
  unfold turnLeft turnRight at *
  rw [←add_assoc] at hu
  exact Passage.estimate hu (Nat.succ_pos _) (h.gap_equations (hi.trans hij).le hjk hn).1
    ((inc_pos hij).trans_le (h.gap_slack hi hij (hjk.trans hn).le))
    ((inc_pos hjk).trans_le (h.gap_slack (hi.trans hij) hjk hn.le)) hs

theorem neighbor_slack (hi : b < i) (hj : j ∈ events b n) (hp : prevJump b n j=i) :
    hSlack i j+1=11*(j-i) := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hj
  have ht : prevJump b n j < j := (previousAt_bound (events b n) hb).2
  rw [hp] at ht
  have hu := (h.previous_candidate hb hn.le).2
  rw [hp] at hu
  have := h.shift_candidate (by omega : b < i+1) ht hn.le
  rw [h.slack_eq hi ht hn.le]
  omega

theorem neighbor_sign (hi : b < i) (hw : Nearest b n i j k)
    (hh : k-j ≤ j-i ∨ hQuot j ≤ hSlack i j) : turnSign i j k := by
  have hv := h.neighbor_slack hi hw.mid hw.first
  have ht := h.neighbor_slack (mem_events.mp hw.mid).1.1 hw.last hw.later
  unfold turnSign
  rw [inc_eq,inc_eq]
  exact Passage.clock_sign hv ht hh
end Cycle
end ZeroSpacing
