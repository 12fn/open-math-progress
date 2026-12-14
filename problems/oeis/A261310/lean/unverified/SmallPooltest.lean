import SearchThree
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Route
variable {b n i j k s t u v p q r d e x y c : ℕ} {l : List ℕ}

def pool : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]

def qLimit (p : ℕ) := if p=3 then 118 else if p=7 then 206 else if p=11 then 132 else 6*p
def rLimit (p q : ℕ) := if q < 9 then 48 else q+2*max p 9

def pass (p : ℕ) := pool.all fun q =>
  if p < q ∧ q ≤ qLimit p then pool.all fun r =>
    if q < r ∧ r ≤ rLimit p q then !(test p q r) else true
  else true

set_option maxHeartbeats 8000000 in
theorem member (hp : p.Prime) (hl : p ≤ 252) : p ∈ pool := by
  have hh : ∀ i : Fin 253, (i:ℕ).Prime → (i:ℕ) ∈ pool := by decide +kernel
  exact hh ⟨p,by omega⟩ hp
end Route
end ZeroSpacing
#check List.all_eq_true
#check Nat.ModEq.of_dvd
#check Nat.modEq_iff_dvd'
#check Nat.ModEq.add_left
#check Nat.ModEq.add_right
#check Nat.modEq_zero_iff_dvd
