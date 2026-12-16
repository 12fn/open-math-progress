import TenDrop6
namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

open ExtraFilter
lemma same (h : eligible p q) : ¬badTen q := by
  obtain ⟨hq,h₄,hs,_⟩ := h
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rintro ⟨h₂,h₅,he⟩
  have hn : (-2:ZMod q)≠0 := neg_ne_zero.mpr (Circle.two_ne hq h₂)
  have hm : (5:ZMod q)≠0 := by
    have hq' : q≠5 := by omega
    have hu : ¬q ∣ 5 := by intro h;exact hq' ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 5 q).mp hu
  have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=q) (by decide) h₂
  have ht : IsSquare (-2:ZMod q) ↔ IsSquare (5:ZMod q) := by
    rw [show (-10:ZMod q)= -2*5 by ring] at hs
    constructor
    · exact fun h => by simpa only [mul_div_cancel_left₀ _ hn] using hs.div h
    exact fun h => by simpa only [mul_div_cancel_right₀ _ hm] using hs.div h
  have hh : IsSquare (-2:ZMod q) ↔ IsSquare (q:ZMod 5) := ht.trans (by simpa using hr.symm)
  rw [ZMod.exists_sq_eq_neg_two_iff h₂] at hh
  have ht' := five_iff q
  rw [← hh] at ht'
  rw [bne_iff_ne] at he
  cases ha : oddFive q <;> simp [ha] at ht' he <;> omega
end FourSquareRefinement.TenSieve
