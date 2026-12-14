import OrQuartic6
namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

def D (x y : ℕ) := x^4+10*y^4
def eligible (p q : ℕ) :=
  q.Prime ∧ q%4=3 ∧ IsSquare (-10:ZMod q) ∧ ¬IsSquare (q:ZMod p)
def small (q x y : ℕ) :=
  x.Coprime y ∧ q ∣ D x y ∧ 0<D x y ∧ D x y<7*q^2 ∧
    (D x y<q^2 ∨ (D x y<2*q^2 ∧ x%2=0) ∨ x%2=1 ∧ y%2=1)

lemma divisor (hc : x.Coprime y) (hl : l.Prime) (hd : l ∣ D x y) :
    IsSquare (-10:ZMod l) := by
  have : Fact l.Prime := ⟨hl⟩
  have he := (ZMod.natCast_eq_zero_iff _ l).mpr hd
  unfold D at he
  push_cast at he
  have hy : (y:ZMod l)≠0 := by
    intro hh
    rw [hh] at he
    simp at he
    have hx := (ZMod.natCast_eq_zero_iff _ l).mp he
    exact hl.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hx ((ZMod.natCast_eq_zero_iff _ l).mp hh))
  refine ⟨(x:ZMod l)^2/y^2,?_⟩
  field_simp
  linear_combination -he

lemma no_three (hc : x.Coprime y) : ¬3 ∣ D x y := by
  intro h
  obtain ⟨z,hz⟩ := divisor hc (by decide : Nat.Prime 3) h
  exact (show ∀ z : ZMod 3, (-10:ZMod 3)≠z*z by decide) z hz

lemma residues (x y : ℕ) :
    (x%2=0 → D x y%2=0) ∧ (x%2=1 → y%2=1 → D x y%4=3) := by
  have hf : D x y%4=((x%4)^4+10*(y%4)^4)%4 := by
    unfold D
    simp only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod]
  have h₁ := Nat.mod_lt x (by decide : 0<4)
  have h₂ := Nat.mod_lt y (by decide : 0<4)
  generalize hx : x%4=a at *
  generalize hy : y%4=b at *
  interval_cases a <;> interval_cases b <;> norm_num at hf <;> omega
end FourSquareRefinement.TenSieve
