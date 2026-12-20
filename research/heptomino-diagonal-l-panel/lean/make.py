"""Encode the cell witness as bounding boxes and signed permutations."""
from pathlib import Path
from itertools import product

def describe(line):
    it = iter(map(int, line.split()))
    t = set(zip(it,it))
    a,b = map(min,zip(*t))
    for exchange, rev, flip in product([False,True], repeat=3):
        expected = set()
        for x,y in ((0,0),(1,0),(2,0),(3,0),(4,0),(1,1),(2,1)):
            if rev: x = 4-x
            if flip: y = 1-y
            if exchange: x,y = y,x
            expected.add((a+x,b+y))
        if expected == t:
            return f'⟨{a}, {b}, {exchange}, {rev}, {flip}⟩'.lower()
    raise ValueError(line)

ts = [describe(s) for s in Path('cert/tiles.txt').read_text().splitlines()]
print(Path('lean/template').read_text().replace('-- TILES',',\n   '.join(ts)),end='')
import sys
if '--all' in sys.argv:
    lines = Path('cert/all.txt').read_text().splitlines()
    assert len(lines)==24*135
    print("""
namespace Panel
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- A scalar invariant suffices to distinguish these particular partitions.
def blockScore (s : List Cell) : Nat :=
  ((s.map (fun q => q.1*33+q.2)).sum)^3

def score (ps : List Placement) : Nat :=
  (ps.map (fun p => blockScore (heptomino.map (place p)))).sum

theorem permSum {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem blockInvariant {a b : List Cell} (h : a.Perm b) :
    blockScore a = blockScore b := by
  unfold blockScore
  rw [permSum (h.map (fun q => q.1 * 33 + q.2))]

theorem scoreInvariant {a b : List Placement} (h : a.Perm b) :
    score a = score b :=
  permSum (h.map _)
""")
    for i in range(24):
        desc = [describe(s) for s in lines[i*135:(i+1)*135]]
        print(f"def t{i} : List Placement :=\n  ["+',\n   '.join(desc)+']')
        print(f"""
theorem cover{i} : t{i}.length = 135 ∧ Tiles t{i} 33 21 := by
  have hs : reorder (covered t{i}) 11 = board 33 21 := by decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  unfold Tiles
  rw [← hs]
  exact (reorder_perm _ 11).symm
""")
    print('def examples := [' + ', '.join('t'+str(i) for i in range(24)) + ']')
    print("""
theorem atLeast24 :
    ∃ ss : List (List Placement), ss.length = 24 ∧
      (∀ s ∈ ss, s.length = 135 ∧ Tiles s 33 21) ∧
      (ss.map score).Nodup := by
  refine ⟨examples, by decide +kernel, ?_, ?_⟩
  · intro s hs
    simp only [examples, List.mem_cons, List.not_mem_nil, or_false] at hs""")
    print("    rcases hs with " + ' | '.join(['rfl']*24))
    for i in range(24): print(f'    · exact cover{i}')
    print("""  · decide +kernel

#print axioms atLeast24
#print axioms blockInvariant
#print axioms scoreInvariant
end Panel""")
