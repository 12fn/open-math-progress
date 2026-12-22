-- Concrete finite checks using only kernel reduction.
namespace Six
def cities := List.range 6
def rounds := List.range 10
def matrix : List (List Nat) :=
  [[0,30,30,39,42,69], [30,0,42,69,30,39], [30,42,0,33,72,39],
   [39,69,33,0,39,34], [42,30,72,39,0,33], [69,39,39,34,33,0]]
def venues : List (List Nat) :=
  [[3,0,0,2,5,4,0,0,1,0], [1,0,1,1,2,3,4,1,1,5], [1,4,5,2,2,2,3,0,2,2],
   [3,3,0,1,4,3,3,3,5,2], [4,4,1,5,4,4,4,3,2,0], [4,3,5,5,5,2,0,1,5,5]]

def atCell (t : List (List Nat)) (i j : Nat) :=
  (t[i]?.getD [])[j]?.getD 100

def metric (t : List (List Nat)) : Bool :=
  let d := atCell t
  cities.all fun i => cities.all fun j =>
    d i j == d j i && ((d i j == 0) == (i == j)) &&
      cities.all fun k => decide (d i j ≤ d i k + d k j)

def legal (t : List (List Nat)) : Bool :=
  let v := atCell t
  let game := fun i j r => i != j && (v i r == j || v j r == i)
  cities.all fun i =>
    (rounds.all fun r =>
      decide (v i r < 6) && v (v i r) r == v i r &&
      cities.countP (fun j => game i j r) == 1) &&
    (cities.all fun j =>
      (i == j || rounds.countP (fun r => v i r == j) == 1) &&
      (List.range 9).all fun r => !(game i j r && game i j (r+1))) &&
    (List.range 7).all fun r =>
      (List.range 4).any fun k => (v i r == i) != (v i (r+k) == i)

def cost (d t : List (List Nat)) : Nat :=
  (cities.map fun i =>
    let p := fun r => if r == 0 || r == 11 then i else atCell t i (r-1)
    ((List.range 11).map fun r => atCell d (p r) (p (r+1))).sum).sum

set_option maxHeartbeats 1000000
theorem distances : metric matrix = true := by decide +kernel
theorem schedule : legal venues = true := by decide +kernel
theorem distanceTotal : cost matrix venues = 1544 := by decide +kernel
#print axioms distances
#print axioms schedule
#print axioms distanceTotal
end Six
