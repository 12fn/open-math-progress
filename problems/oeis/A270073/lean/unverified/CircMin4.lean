import CircAny4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

abbrev Index (n : ℕ) := Family n.primeFactorsList
noncomputable def value (n : ℕ) := evalQ n.primeFactorsList (listing n)

lemma value_norm (hn : 0<n) (x : Index n) : normSq (value n x)=n := by
  rw [value,eval_norm,Nat.prod_primeFactorsList hn.ne']

theorem multiple (hn : 0<n) :
    Good (n*m) ↔ ∃ (x : Index n) (b : ℍ[ℤ]), normSq b=m ∧ hit (value n x*b) := by
  constructor
  · intro h
    obtain ⟨w,hw,ht⟩ := from_good h
    obtain ⟨x,b,hb,rfl⟩ := cut (m:=m) (w:=w) (listing n)
      (by rwa [Nat.prod_primeFactorsList hn.ne'])
    exact ⟨x,b,hb,accepts_hit ht⟩
  rintro ⟨x,b,hb,ht⟩
  exact hit_good (by rw [map_mul,value_norm hn,hb,Nat.cast_mul]) ht

theorem double_word (hn : 0<n) (hm : 0 < m) :
    Good (n*m) ↔ ∃ (x : Index n) (y : Index m), hit (value n x*value m y) := by
  rw [multiple hn]
  constructor
  · rintro ⟨x,b,hb,ht⟩
    obtain ⟨y,e,he,rfl⟩ := cut (m:=1) (w:=b) (listing m)
      (by rwa [Nat.prod_primeFactorsList hm.ne',mul_one])
    rw [← mul_assoc] at ht
    exact ⟨x,y,(hit_unit (by simpa using he) _).mp ht⟩
  rintro ⟨x,y,h⟩
  exact ⟨x,value m y,value_norm hm y,h⟩


end FourSquareRefinement.Circle
