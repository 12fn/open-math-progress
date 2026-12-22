import Parts

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def bases7 : List Word := [[0,1,5,11,13],[0,30,33,22,18],[0,17,32,26,16]]
def bases9 : List Word := [[0,1,5,11,13],[0,17,40,24,43],[0,14,42,34,30],[0,35,22,21,15]]

theorem groups7 : ExactPairs 35 105 (translate 35 1 35 bases7) (fun p => p.1%7 != p.2%7) := by
  apply checked
  decide +kernel

theorem groups9 : ExactPairs 45 180 (translate 45 1 45 bases9) (fun p => p.1%9 != p.2%9) := by
  apply checked
  decide +kernel

#print axioms groups7
#print axioms groups9
