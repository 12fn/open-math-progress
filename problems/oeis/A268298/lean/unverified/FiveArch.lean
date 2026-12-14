import FiveAJoin
open Finset OMA.S_oeis_a268298
namespace A268298

lemma five_arch {x y : ℕ} (hx : 2000 ≤ x) (hxy : x<y) (hy : y<5*x) (ho : Odd x)
    (he : fiveA x y = fiveA y x + (x*y).choose 4 ∨ fiveA y x = fiveA x y + (x*y).choose 4) :
    12*x<5*y ∧ 2*y<5*x := by
  have hh := five_error hx hxy.le hy
  constructor
  · by_contra! h
    by_cases h1 : 5*y ≤ 6*x
    · have := five_early hx hxy h1
      omega
    have := five_intervals hx hxy (by omega) h
    omega
  by_contra! h
  have := five_high hx h ho
  omega
