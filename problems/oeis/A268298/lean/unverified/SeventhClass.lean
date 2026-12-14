import PeriodBand
open Finset OMA.S_oeis_a268298
namespace A268298

lemma one_period_band {p k b m w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 1 [MOD 3]) (hb : 3 ≤ b) (hl : 2*p^b < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^b)
    (hjb : 3^w < b) (hjm : b+m ≤ 2*3^w)
    (ha : b+m<2*3^w ∨ 3^(k+1)<p^b ∨ m=1) :
    a (3^k*p^(b+2*m)) ≠ 1 := by
  have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
  exact period_band (w:=w) hp hp' hb hl hu (by decide : 0 < 1) h1
    (fun _ _ => one_dvd _) (one_mul _).symm hjb hjm ha (.inl rfl)

theorem seventh_class {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^7)=1) : p ≡ 2 [MOD 3] := by
  obtain ⟨hp',hh⟩ := seventh_restriction hp hp3 he
  rcases hh with hu|⟨hu,hl⟩
  · have hl : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h =>
      cofactor_cubic hp hp3 (by decide : 0 < 7) h he
    exact (odd_near_three (s:=3) hp hp' (by decide) hl hu he).2.2.2.1
  rcases three_classes hp hp3 with hc|hc
  · exact (one_period_band (w:=1) (m:=1) hp hp' hc (by decide) hl hu
      (by decide) (by decide) (by omega) he).elim
  exact hc
#print axioms seventh_class
