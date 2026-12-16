import GridReach
namespace RieselBatch

def directSeed (k n j : ℕ) :=
  let m := (k <<< n)-1
  turns k n (n-2-j) (((ladder m 3 k 19).1 <<< n)%m)

set_option maxHeartbeats 0 in
def gridSeedExample := eval% directSeed 267763 264115 71027

end RieselBatch
