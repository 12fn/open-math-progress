import RotorUnits4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

def primeSearch (p : ℕ) (v : ℍ[ℤ]) := ∃ a : ℍ[ℤ], small p a ∧ hit (run p 1 v a).2

theorem prime_iff (hp : p.Prime) (hl : 16<p) (hv : normSq v=p) :
    Good p ↔ primeSearch p v := by
  constructor
  · intro h
    obtain ⟨w,hw,ht⟩ := from_good h
    obtain ⟨a,e,ha,he,hh⟩ := prime_cover hp hl hv hw
    exact ⟨a,ha,(hit_unit he _).mp (hh.symm ▸ accepts_hit ht)⟩
  rintro ⟨a,ha,ht⟩
  exact hit_good (run_one hp hl hv ha).2 ht

theorem from_multiple (hp : p.Prime) (hl : 16<p) (hs : 0<s) (hu : s<p)
    (hv : normSq v=(p:ℤ)*s) : Good p ↔ primeSearch p (reduce p s v).2 :=
  prime_iff hp hl (start hs hv (by rwa [hp.minFac_eq]))


end FourSquareRefinement.Rotor
