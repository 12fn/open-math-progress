import Barrier3
namespace FourSquareRefinement.Core

variable {n p : ℕ} {a b d m : ℤ}

lemma factorDiv (hn : Squarefree n) (hp : p.Prime) (hd : p ∣ n)
    (h : (p:ℤ)^2 ∣ (n:ℤ)*m^2) : (p:ℤ) ∣ m := by
  obtain ⟨k,rfl⟩ := hd
  have hk : ¬p ∣ k := fun ha => hp.not_isUnit (hn p (mul_dvd_mul_left _ ha))
  rw [Nat.cast_mul,sq,mul_assoc] at h
  have hp' := Nat.prime_iff_prime_int.mp hp
  have ht := (mul_dvd_mul_iff_left hp'.ne_zero).mp h
  exact hp'.dvd_of_dvd_pow ((hp'.dvd_or_dvd ht).resolve_left (mt Int.natCast_dvd_natCast.mp hk))

lemma oneRoot {a b m : ℤ} (hn : Squarefree n) (hp : p.Prime) (hd : p ∣ n)
    (hm : m≠0) (he : a^2+d*b^2=(n:ℤ)*m^2) : IsSquare ((-d:ℤ):ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := congrArg (fun z : ℤ => (z:ZMod p)) he
  push_cast at h ⊢
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul] at h
  by_cases hb : (b:ZMod p)=0
  · have ha : (a:ZMod p)=0 := sq_eq_zero_iff.mp (by simpa [hb] using h)
    obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    rw [hx,hy] at he
    obtain ⟨z,hz⟩ := factorDiv hn hp hd (m:=m) ⟨x^2+d*y^2,by rw [← he]; ring⟩
    have hz' : z≠0 := right_ne_zero_of_mul (hz ▸ hm : (p:ℤ)*z≠0)
    have he' : x^2+d*y^2=(n:ℤ)*z^2 := by
      apply mul_left_cancel₀ (show (p:ℤ)^2 ≠ 0 by have := hp.pos; positivity)
      rw [hz] at he
      linear_combination he
    simpa using oneRoot hn hp hd hz' he'
  refine ⟨(a:ZMod p)/b,?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hb)]
  linear_combination -h
termination_by m.natAbs
decreasing_by
  rw [hz,Int.natAbs_mul,Int.natAbs_natCast]
  have := Int.natAbs_pos.mpr hz'
  nlinarith [hp.two_le]

theorem roots (hn : Squarefree n) (hm : m≠0) (he : a^2+d*b^2=(n:ℤ)*m^2) :
    IsSquare ((-d:ℤ):ZMod n) :=
  localRoots hn _ fun _ hp hd => oneRoot hn hp hd hm he

end FourSquareRefinement.Core
