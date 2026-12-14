import Mathlib
def T (z : Nat) := z * (z+1) / 2
def tris (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (tris i k) ||| (tris (i+2^k) k <<< (T (i+2^k)-T i))
def W (i : ℕ) := i * (i.factorization.prod fun p e => p^(e-1) * (p-1))
def shifts (m : ℕ) (j : ℕ) : ℕ :=
  (List.range j).foldl (fun a i => a ||| (m <<< W (i+1))) 0
def multi (m : ℕ) (k : ℕ) :=
  (List.range k).foldl (fun a i =>
     let hit := m <<< (i^4)
     (a.1 ||| hit, a.2 ||| (a.1 &&& hit))) ((0,0) : ℕ × ℕ)
def failx := [0,1,2,6,7,10,11,20,25,26,32,40,82,89,101,105,120,183,305,416,470,500,725,6135,7460,25430,90285].foldl (fun a i => a ||| (1 <<< i)) (0 : ℕ)
def mask (n : ℕ) : ℕ := (1 <<< n)-1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem probe : (((multi (shifts (tris 1 11) 1100) 38).2 ||| failx) &&& mask 2000001) = mask 2000001 := by
  decide +kernel
#print axioms probe
