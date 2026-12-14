import Scanning
namespace A239428.Seg
open OMA.S_oeis_a239428 Nat

def window (p i L : ℕ) := (p >>> i) &&& (2^L-1)

def go (a b q j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c, s => (c,s)
  | r+1, k, c, s =>
    let v := c + (b.testBit (2*k+1)).toNat - (a.testBit (k+1)).toNat
    go a b q j r (k+1) v (s ||| ((q.testBit (v-j)).toNat <<< (k+1)))

def block (p i c B : ℕ) : ℕ × ℕ :=
  go (window p i (B+1)) (window p (2*i) (2*B+1)) (window p (c-B) (2*B+1))
    (c-B) B 0 c 0

def segments (p B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c, s => (c,s)
  | r+1, i, c, s =>
    let t := block p i c B
    segments p B r (i+B) t.1 (s ||| (t.2 <<< i))

def small := scan (sieve 6500 13 80) 3237 1 1 0

def correct (i c d : ℕ) : Bool :=
  let p := sieve 2000003 21 1413
  let t := segments p 1000 45 i c small
  let s := segments p 1000 5 (i+45000) t.1 t.2
  t.1 == d && window (combine s.2 3237).2 (i+3238) 46763 == 2^46763-1
set_option maxRecDepth 240000
set_option maxHeartbeats 8000000
set_option Elab.async false
theorem cert50001 : correct 50001 4459 8013 = true := by decide +kernel
theorem cert95001 : correct 95001 8013 11423 = true := by decide +kernel
theorem cert140001 : correct 140001 11423 14777 = true := by decide +kernel
theorem cert185001 : correct 185001 14777 18021 = true := by decide +kernel
theorem cert230001 : correct 230001 18021 21284 = true := by decide +kernel
theorem cert275001 : correct 275001 21284 24466 = true := by decide +kernel
theorem cert320001 : correct 320001 24466 27648 = true := by decide +kernel
theorem cert365001 : correct 365001 27648 30802 = true := by decide +kernel
theorem cert410001 : correct 410001 30802 33943 = true := by decide +kernel
theorem cert455001 : correct 455001 33943 36960 = true := by decide +kernel
theorem cert500001 : correct 500001 36960 40027 = true := by decide +kernel
theorem cert545001 : correct 545001 40027 43139 = true := by decide +kernel
theorem cert590001 : correct 590001 43139 46183 = true := by decide +kernel
theorem cert635001 : correct 635001 46183 49195 = true := by decide +kernel
theorem cert680001 : correct 680001 49195 52212 = true := by decide +kernel
theorem cert725001 : correct 725001 52212 55232 = true := by decide +kernel
theorem cert770001 : correct 770001 55232 58198 = true := by decide +kernel
theorem cert815001 : correct 815001 58198 61180 = true := by decide +kernel
theorem cert860001 : correct 860001 61180 64142 = true := by decide +kernel
theorem cert905001 : correct 905001 64142 67122 = true := by decide +kernel
theorem cert950001 : correct 950001 67122 70081 = true := by decide +kernel
end A239428.Seg
