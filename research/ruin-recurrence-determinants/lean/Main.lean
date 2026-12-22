import Recurrence

noncomputable section
namespace Ruin
open Finset
variable (X Y : Law)

def Dhom (h : 0 < X.p 0) := detH (homogeneous X h)
def D8 (h : 0 < conv X Y 0) :=
  detC (seasonal X Y 0 4 (by decide) rfl h) (A X Y) (L X Y) (conv X Y 0)
def D9 (h : 0 < conv X Y 1) :=
  detB (seasonal X Y 1 3 (by decide) rfl h) (A X Y) (L X Y)

theorem Grigutis_Jankauskas (h : 0 < X.p 0) :
    Strong (Dhom X h) ∧ Alternates (Dhom X h) :=
  ⟨fullH _, (fullH _).parity⟩

theorem seasonal8 (h : 0 < conv X Y 0) :
    Strong (fun n => -D8 X Y h n) ∧ Alternates (fun n => -D8 X Y h n) ∧
    ¬ Alternates (D8 X Y h) := by
  have hl : 0 ≤ L X Y := (add_nonneg h.le (conv_nn X Y 1)).trans (L_bound X Y)
  have strong : Strong (fun n => -D8 X Y h n) := fullC _ _ _ _ (A_nn X Y) hl h
  refine ⟨strong, strong.parity, fun bad => ?_⟩
  have h0 := (strong.parity 0).1
  have h1 := (bad 0).1
  linarith

theorem seasonal9 (h0 : conv X Y 0 = 0) (h : 0 < conv X Y 1) :
    ∀ n, 1 ≤ D9 X Y h n ∧ D9 X Y h n ≤ D9 X Y h (n+1) := by
  have hl := L_bound X Y
  rw [h0, zero_add] at hl
  exact fullB _ _ _ (A_nn X Y) (h.trans_le hl)

def zeroLaw : Law where
  p i := if i = 0 then 1 else 0
  nn i := by split <;> simp
  mass N := by by_cases e : 0 ∈ range N <;> simp [e]

theorem zeroMass : 0 < conv zeroLaw zeroLaw 0 := by simp [conv, zeroLaw]

theorem counterexample : D8 zeroLaw zeroLaw zeroMass 0 = -4 := by
  simp [D8, detC, C, initial, v4, A, L, conv, sum_range_succ, zeroLaw]
  ring

#print axioms Grigutis_Jankauskas
#print axioms seasonal8
#print axioms seasonal9
#print axioms counterexample
end Ruin
