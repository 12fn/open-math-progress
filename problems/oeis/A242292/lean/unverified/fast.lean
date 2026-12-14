def fastLeaf (m g n : ℕ) : Bool :=
  (decide (g < m) && Nat.gcd (m/g) g == 1) || g^n % m != 0

def fastSweep (s : ℕ) : ℕ → ℕ → Bool
  | 0, w => s == 1 || s == 5 || s == 16 ||
      fastLeaf (term s) (Nat.gcd w (term s)) s
  | d+1, w =>
    let left := blockProd s d
    let t := s+2^d
    fastSweep s d (w % left) && fastSweep t d (w * left % blockProd t d)
