import Multi
namespace RieselBatch

def completeSeed (k n x : ℕ) : ℕ :=
  advance k n ((1 <<< n)-1) ((k <<< n)-1) (n-2-depth n-n/2) x

def markers (k n B j initial : ℕ) : List ℕ :=
  let gen := advance k n ((1 <<< n)-1) ((k <<< n)-1)
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (gen B x)
  go j initial

end RieselBatch
