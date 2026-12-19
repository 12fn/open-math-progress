import Game
import Mathlib.Tactic.Tauto

namespace Subtraction

def carry (P : ℕ → Prop) (t : ℕ) := cell P 88 t ∨ past (cell P 156) 1 t
def input (n : ℕ) (P : ℕ → Prop) := past (cell P 188) n

variable {n : ℕ} {P : ℕ → Prop}

@[simp] theorem past_now {f : ℕ → Prop} {t : ℕ} : past f 0 t ↔ f t := by simp [past]

-- Read a row of the wiring table using the general game lemma.

theorem initGate (hn : 0 < n) (hp : Play n P) (t : ℕ) :
    cell P 40 t ↔ t = 0 := by
  have h : cell P 40 t ↔ ¬past (cell P 0) 1 t := by simpa [wires,delay] using gate hn hp (y := 40) (by decide +kernel) t
  rw [h,past,and_iff_left (anchorZero hn hp _)]
  omega

theorem pulseGate (hn : 0 < n) (hp : Play n P) (t : ℕ) :
    cell P 88 t ↔ t = 0 ∨ past (cell P 88) n t := by
  have b : cell P 69 t ↔ ¬cell P 40 t ∧ ¬past (cell P 88) n t := by simpa [wires,delay] using gate hn hp (y := 69) (by decide +kernel) t
  have p : cell P 88 t ↔ ¬ cell P 69 t := by simpa [wires,delay] using gate hn hp (y := 88) (by decide +kernel) t
  rw [p,b,initGate hn hp]
  tauto

theorem carryGate (hn : 0 < n) (hp : Play n P) (t : ℕ) :
    cell P 94 t ↔ ¬carry P t := by
  rw [carry,not_or]
  simpa [wires,delay] using gate hn hp (y := 94) (by decide +kernel) t

theorem inputGate (hn : 0 < n) (hp : Play n P) (t : ℕ) :
    cell P 132 t ↔ ¬input n P t := by
  simpa [wires,delay,input] using gate hn hp (y := 132) (by decide +kernel) t

theorem bothGate (hn : 0 < n) (hp : Play n P) (t : ℕ) :
    cell P 156 t ↔ carry P t ∧ input n P t := by
  have d : cell P 156 t ↔ ¬cell P 94 t ∧ ¬cell P 132 t := by simpa [wires,delay] using gate hn hp (y := 156) (by decide +kernel) t
  rw [d,carryGate hn hp,inputGate hn hp,not_not,not_not]

theorem neitherGate (hn : 0 < n) (hp : Play n P) (t : ℕ) :
    cell P 170 t ↔ ¬carry P t ∧ ¬input n P t := by
  have g : cell P 170 t ↔ ¬cell P 88 t ∧ ¬past (cell P 156) 1 t ∧ ¬input n P t := by
    simpa [wires,delay,input] using gate hn hp (y := 170) (by decide +kernel) t
  rw [g,carry,not_or,and_assoc]

theorem outputGate (hn : 0 < n) (hp : Play n P) (t : ℕ) :
    cell P 188 t ↔ ¬(carry P t ↔ input n P t) := by
  have x : cell P 188 t ↔ ¬cell P 156 t ∧ ¬cell P 170 t := by simpa [wires,delay] using gate hn hp (y := 188) (by decide +kernel) t
  rw [x,bothGate hn hp,neitherGate hn hp]
  tauto

end Subtraction
