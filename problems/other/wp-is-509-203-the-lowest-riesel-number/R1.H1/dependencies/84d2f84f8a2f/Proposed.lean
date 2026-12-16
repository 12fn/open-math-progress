import SpinChain
namespace RieselBatch

def canonical (k n : ℕ) :=
  let m := (k <<< n)-1
  turns k n (n-2-finalDepth n) (((ladder m 3 k 19).1 <<< n)%m)

def readWords (xs : List ℕ) : ℕ :=
  xs.foldl (fun a v => (a <<< 8192) + v) 0

end RieselBatch
