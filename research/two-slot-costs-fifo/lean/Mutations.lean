import Data

-- Alter a potential in a destination row, leaving its support unchanged.
def corruptL (g : Graph) : Graph :=
  let r := row g 1
  g.set 1 (r.1.map (fun e => (e.1,10000,10000)),r.2)
def corruptU (u : Table) : Table :=
  u.set 1 ((u.getD 1 []).set 1 (10000,10000))
example : checkL (corruptL data0) low false 2 alt = false := by decide +kernel
example : checkL (corruptL data1) mid false 2 alt = false := by decide +kernel
example : checkL (corruptL data2) ray true 2 alt = false := by decide +kernel
example : checkU (corruptU data3) low 2 alt = false := by decide +kernel
example : checkU (corruptU data4) tang 2 alt = false := by decide +kernel
example : checkU (corruptU data5) improve 5 five = false := by decide +kernel
example : checkL (corruptL data6) improve true 5 five = false := by decide +kernel
