import WideCert
namespace RieselBatch

def halfway (k n : ℕ) :=
  let m := (k <<< n)-1
  advance k n ((1 <<< n)-1) m (n/2) (ladder m 3 k 19).1

def restPoints (k n B j initial : ℕ) : List ℕ :=
  let gen := advance k n ((1 <<< n)-1) ((k <<< n)-1)
  let s := gen (n-2-depth n-n/2) initial
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (gen B x)
  go j s

end RieselBatch
