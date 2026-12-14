import CircWalkCover4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

theorem least_block (hp : p.Prime) (ht : p≠2) (k : ℕ)
    (hn : 0<n) (hm : LeastMultiplier n (p^(k+1)*m)) :
    ∃ (x : Index n) (a : Label p) (y : Branch hp k a) (b : ℍ[ℤ]),
      normSq b=m ∧ hit (value n x*(walk hp k a y*b)) := by
  obtain ⟨x,w,hw,hh⟩ := (multiple hn).mp hm.rep
  have hz := primitive_tail hn hm hw hh hp.one_lt
  have he := Nat.prod_primeFactorsList (pow_pos hp.pos (k+1)).ne'
  obtain ⟨u,v,hv,rfl⟩ := cut (w:=w) (m:=m) (listing (p^(k+1))) (by rwa [he])
  have hp' : modQ p (value (p^(k+1)) u)≠0 := by
    intro ha
    apply hz
    rw [mod_mul,show modQ p (evalQ _ _ u)=0 from ha,zero_mul]
  have hq := value_norm (pow_pos hp.pos (k+1)) u
  rw [Nat.cast_pow] at hq
  obtain ⟨a,y,e,hee,hue⟩ := walk_cover hp ht k hq hp'
  change hit (value n x*(value (p^(k+1)) u*v)) at hh
  rw [hue,mul_assoc (walk hp k a y)] at hh
  exact ⟨x,a,y,e*v,by rw [map_mul,hee,hv,one_mul],hh⟩


end FourSquareRefinement.Circle
