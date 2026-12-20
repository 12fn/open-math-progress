import Fork

namespace Hex

abbrev Point := Int × Int

def neighbors (p : Point) : List Point :=
  let (x,y) := p
  [(x+1,y),(x,y+1),(x-1,y+1),(x-1,y),(x,y-1),(x+1,y-1)]

/-- After the first tile each has exactly one neighboring predecessor. -/
def grows (seen : List Point) : List Point → Prop
  | [] => True
  | p :: ps => (p ∉ seen ∧ ((neighbors p).filter (· ∈ seen)).length = 1) ∧
      grows (p :: seen) ps

def treeOrder (cs : List Point) : Prop :=
  match cs with
  | [] => False
  | p :: ps => grows [p] ps

/-- Scaled by three in the axial basis, in counterclockwise order. -/
def corners (p : Point) : List Point :=
  let x := 3*p.1
  let y := 3*p.2
  [(x+2,y-1),(x+1,y+1),(x-1,y+2),(x-2,y+1),(x-1,y-1),(x+1,y-2)]

def sides (p : Point) : List (Point × Point) :=
  let vs := corners p
  let es := vs.zip (vs.drop 1 ++ vs.take 1)
  es ++ es.map Prod.swap

def drawnEdges {n : Nat} (G : Graph n) (labels : List Point) :=
  let atV := fun v : Fin n => labels[v.val]?.getD (0,0)
  (List.finRange n).flatMap fun v => (G v).map fun w => (atV v, atV w)

def realizes {n : Nat} (G : Graph n) (cs labels : List Point) : Prop :=
  labels.length = n ∧ labels.Nodup ∧
  labels.toFinset = (cs.flatMap corners).toFinset ∧
  (drawnEdges G labels).toFinset = (cs.flatMap sides).toFinset

def Catacondensed {n : Nat} (G : Graph n) : Prop :=
  ∃ cs labels, treeOrder cs ∧ realizes G cs labels

def forkCells : List Point :=
  [(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (5, 0)]

def forkLabels : List Point :=
  [(-2, 1), (-1, -1), (-1, 2), (1, 1), (2, -1), (1, -2), (2, 2), (4, 1), (5, -1), (4, -2), (1, 4), (2, 5), (4, 4), (5, 2), (5, 5), (7, 4), (8, 2), (7, 1), (8, 5), (10, 4), (11, 2), (10, 1), (11, 5), (13, 4), (14, 2), (13, 1), (10, 7), (11, 8), (13, 7), (14, 5), (16, 1), (17, -1), (16, -2), (14, -1)]

set_option maxHeartbeats 2000000 in
theorem forkGeometry : treeOrder forkCells ∧ realizes fork forkCells forkLabels := by
  simp only [treeOrder, forkCells, grows, realizes]
  decide +kernel

def exampleGCells : List Point :=
  [(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (4, 3), (3, 4)]

def exampleGLabels : List Point :=
  [(-2, 1), (-1, -1), (-1, 2), (1, 1), (2, -1), (1, -2), (2, 2), (4, 1), (5, -1), (4, -2), (1, 4), (2, 5), (4, 4), (5, 2), (5, 5), (7, 4), (8, 2), (7, 1), (8, 5), (10, 4), (11, 2), (10, 1), (11, 5), (13, 4), (14, 2), (13, 1), (10, 7), (11, 8), (13, 7), (14, 5), (10, 10), (11, 11), (13, 10), (14, 8), (8, 11), (7, 13), (8, 14), (10, 13)]

set_option maxHeartbeats 2000000 in
theorem exampleGGeometry : treeOrder exampleGCells ∧ realizes exampleG exampleGCells exampleGLabels := by
  simp only [treeOrder, exampleGCells, grows, realizes]
  decide +kernel

def hOneCells : List Point :=
  [(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (5, 2)]

def hOneLabels : List Point :=
  [(-2, 1), (-1, -1), (-1, 2), (1, -2), (1, 1), (1, 4), (2, -1), (2, 2), (2, 5), (4, -2), (4, 1), (4, 4), (5, -1), (5, 2), (5, 5), (7, 1), (7, 4), (8, 2), (8, 5), (10, 1), (10, 4), (10, 7), (11, 2), (11, 5), (11, 8), (13, 1), (13, 4), (13, 7), (14, 2), (14, 5), (14, 8), (16, 4), (16, 7), (17, 5)]

set_option maxHeartbeats 2000000 in
theorem hOneGeometry : treeOrder hOneCells ∧ realizes hOne hOneCells hOneLabels := by
  simp only [treeOrder, hOneCells, grows, realizes]
  decide +kernel

def hTwoCells : List Point :=
  [(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1), (5, 0), (6, 0)]

def hTwoLabels : List Point :=
  [(-2, 1), (-1, -1), (-1, 2), (1, -2), (1, 1), (1, 4), (2, -1), (2, 2), (2, 5), (4, -2), (4, 1), (4, 4), (5, -1), (5, 2), (5, 5), (7, 1), (7, 4), (8, 2), (8, 5), (10, 1), (10, 4), (11, 2), (11, 5), (13, 1), (13, 4), (14, -1), (14, 2), (16, -2), (16, 1), (17, -1), (17, 2), (19, -2), (19, 1), (20, -1)]

set_option maxHeartbeats 2000000 in
theorem hTwoGeometry : treeOrder hTwoCells ∧ realizes hTwo hTwoCells hTwoLabels := by
  simp only [treeOrder, hTwoCells, grows, realizes]
  decide +kernel

def batCells : List Point :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (-1, 1), (0, -1), (3, 1), (4, -1)]

def batLabels : List Point :=
  [(-5, 4), (-4, 2), (-4, 5), (-2, -2), (-2, 1), (-2, 4), (-1, -4), (-1, -1), (-1, 2), (1, -5), (1, -2), (1, 1), (2, -4), (2, -1), (2, 2), (4, -2), (4, 1), (5, -1), (5, 2), (7, -2), (7, 1), (7, 4), (8, -1), (8, 2), (8, 5), (10, -2), (10, 1), (10, 4), (11, -4), (11, -1), (11, 2), (13, -5), (13, -2), (14, -4)]

set_option maxHeartbeats 2000000 in
theorem batGeometry : treeOrder batCells ∧ realizes bat batCells batLabels := by
  simp only [treeOrder, batCells, grows, realizes]
  decide +kernel

end Hex
