import Verify

namespace A211384Partial
open OMA.S_oeis_a211384

/-- A sparse table with fixed depth. Addresses are read from their low bits. -/
inductive ValueTree where
  | leaf (v : ℕ)
  | fork (lo hi : ValueTree)
  deriving Inhabited

namespace ValueTree

def lower : ValueTree → ValueTree
  | leaf v => leaf v
  | fork l _ => l

def upper : ValueTree → ValueTree
  | leaf v => leaf v
  | fork _ r => r

def atLeaf : ValueTree → ℕ
  | leaf v => v
  | fork _ _ => 0

def read : ℕ → ValueTree → ℕ → ℕ
  | 0, tree, _ => atLeaf tree
  | k+1, tree, i =>
    read k (if i%2=0 then lower tree else upper tree) (i/2)

def write : ℕ → ValueTree → ℕ → ℕ → ValueTree
  | 0, _, _, v => leaf v
  | k+1, tree, i, v =>
    if i%2=0 then fork (write k (lower tree) (i/2) v) (upper tree)
    else fork (lower tree) (write k (upper tree) (i/2) v)

theorem read_leaf (k i v : ℕ) : read k (leaf v) i = v := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [read, lower, upper, ih]

theorem read_write (k : ℕ) (tree : ValueTree) (i j v : ℕ)
    (hi : i < 2^k) (hj : j < 2^k) :
    read k (write k tree i v) j = if j=i then v else read k tree j := by
  induction k generalizing tree i j with
  | zero =>
    simp only [pow_zero] at hi hj
    have : j=i := by omega
    simp [read, write, atLeaf, this]
  | succ k ih =>
    simp only [Nat.pow_succ] at hi hj
    have hi' : i/2 < 2^k := by omega
    have hj' : j/2 < 2^k := by omega
    by_cases hei : i%2=0 <;> by_cases hej : j%2=0
    all_goals simp only [read, write, hei, hej, if_true, if_false, lower, upper]
    all_goals first
      | (rw [ih _ _ _ hi' hj']; split_ifs <;> first | rfl | omega)
      | (rw [if_neg (show j ≠ i by omega)])

def compute (k : ℕ) : ℕ → ValueTree
  | 0 => leaf 0
  | n+1 =>
    let previous := compute k n
    write k previous (n+1) (valueFrom (read k previous) (n+1))

theorem compute_spec (k n : ℕ) (hn : n < 2^k) {i : ℕ} (hi : i ≤ n) :
    read k (compute k n) i = a i := by
  induction n generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp [compute, read_leaf, show a 0=0 by rfl]
  | succ n ih =>
    rw [compute, read_write _ _ _ _ _ hn (by omega)]
    split
    · rename_i he
      subst i
      exact valueFrom_correct fun d hd => ih (by omega) (by omega)
    · exact ih (by omega) (by omega)

end ValueTree
end A211384Partial
