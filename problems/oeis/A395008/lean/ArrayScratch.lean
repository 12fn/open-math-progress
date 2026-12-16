import Mathlib
example (n : ℕ) (hn : n%3=2) (hm : n ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ)) : False := by
  simp at hm
  omega
