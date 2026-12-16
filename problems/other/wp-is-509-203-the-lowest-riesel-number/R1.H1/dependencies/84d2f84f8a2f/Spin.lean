import Remaining
namespace RieselBatch

def spun (k n mask offset m z : ℕ) :=
  ((z >>> n)+k*(z &&& mask)+offset)%m

def spin (k n y : ℕ) : ℕ → ℕ
  | 0 => y
  | j+1 =>
    let x := spin k n y j
    spun k n ((1 <<< n)-1) (((k-2) <<< n)-1) ((k <<< n)-1) (x*x)

def turn (k n mask offset m : ℕ) : ℕ → ℕ → ℕ
  | 0,y => y
  | j+1,y => turn k n mask offset m j (spun k n mask offset m (y*y))

def turns (k n j y : ℕ) :=
  turn k n ((1 <<< n)-1) (((k-2) <<< n)-1) ((k <<< n)-1) j y

end RieselBatch
