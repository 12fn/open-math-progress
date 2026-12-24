/-- The colour that a vertex gets: the smallest of 1, 2, … that is not in the list `l` (0 = not coloured yet). -/
def free (l : List Nat) : Nat → Nat → Nat
  | 0, c => c
  | k + 1, c => if l.elem c then free l k (c + 1) else c

/-- Colour the vertex `v`. `col` is the list of colours, `adj` the list of neighbours of every vertex. -/
def paint (adj : List (List Nat)) (col : List Nat) (v : Nat) : List Nat :=
  col.set v (free ((adj.getD v []).map fun u => col.getD u 0) 4 1)

/-- Sum over all orders of the vertices in `left`: how many vertices end with colour 1 or 2. -/
def total (adj : List (List Nat)) : Nat → List Nat → List Nat → Nat
  | 0, _, col => (col.filter fun c => c == 1 || c == 2).length
  | k + 1, left, col => (left.map fun v => total adj k (left.erase v) (paint adj col v)).sum

def path6 : List (List Nat) := [[1], [0, 2], [1, 3], [2, 4], [3, 5], [4]]
/-- Vertex 0 has the neighbours 1, 2, 4; then 2 – 3 and 4 – 5. -/
def spider122 : List (List Nat) := [[1, 2, 4], [0], [0, 3], [2], [0, 5], [4]]

def sumOrders (adj : List (List Nat)) : Nat := total adj 6 (List.range 6) (List.replicate 6 0)

theorem path6_sum : sumOrders path6 = 3970 := by decide +kernel
theorem spider122_sum : sumOrders spider122 = 3930 := by decide +kernel
theorem spider_smaller : sumOrders spider122 < sumOrders path6 := by rw [path6_sum, spider122_sum]; decide

#print axioms spider_smaller
