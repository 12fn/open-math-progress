import Upper
import Case0000

namespace B8
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Put both legs of 0 vs 1 in slot 4.
def badGames : Calendar := fun p => if p == (0,1) then (4,4) else games p
example : ¬ valid witness badGames := by
  unfold valid patterns rowOK
  decide +kernel

-- Drop the entire two-node proof for one reachable matrix in Case0000.
def missing : Rows := ⟨5781,10666,5466,10858,9578,10917,6805,5461⟩
noncomputable def damaged (r : Rows) : Cut :=
  if key r == key missing then .stop else hints0000 r
example : launch false false false false damaged = false := by decide +kernel

end B8
