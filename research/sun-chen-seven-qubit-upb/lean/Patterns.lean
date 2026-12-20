import Verify

namespace UPB
namespace Patterns

def related (s : List ℕ) (i j : Row) := gram good s i j != 0

def graph (s : List ℕ) :=
  (allRows.flatMap fun i => allRows.map fun j => (i,j)).filter fun e =>
    e.1 < e.2 && related s e.1 e.2

theorem once : allRows.all fun i => allRows.all fun j => i == j ||
    (sites.filter fun c => letter c i == -letter c j).length == 1 := by decide +kernel

theorem messages : (graph [1,2,3,4]).length = 18 ∧
    (graph [1,2,3,4]).all (fun e => allRows.all fun i =>
      i == e.1 || i == e.2 || !(related [1,2,3,4] i e.1 && related [1,2,3,4] i e.2)) :=
  by decide +kernel

def reach (s : List ℕ) : ℕ → List Row
  | 0 => [0]
  | k+1 =>
    let found := reach s k
    allRows.filter fun i => found.any (related s i)

def linked (s : List ℕ) := (reach s 10).length == 11

theorem connected :
    (sites.sublists.filter fun s => s.length == 4 || s.length == 5).all
      (fun s => linked s && linked (side s)) := by decide +kernel

def pivot (c : ℕ) (rest : List ℕ) (i j : Row) (tail : List Row) :=
  letter c i == letter c j && (tail.all fun k => letter c i != letter c k) &&
    rest.any fun t => letter t i != letter t j

theorem rank :
    pivot 2 [3,4,6] 0 3 [8,9,5,7,1,2] &&
    pivot 3 [4,6] 8 9 [5,7,1,2] &&
    pivot 4 [6] 5 7 [1,2] &&
    (letter 6 1 != letter 6 2) &&
    ([0,1,2,3] : List Row).all (fun i => ([0,1,2,3] : List Row).all fun j =>
      i == j || ([1,5,7] : List ℕ).any (fun c => letter c i == -letter c j)) := by
  decide +kernel

end Patterns
end UPB
#print axioms UPB.Patterns.once
#print axioms UPB.Patterns.messages
#print axioms UPB.Patterns.connected
#print axioms UPB.Patterns.rank
