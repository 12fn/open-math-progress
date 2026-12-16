import BandRecip

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

def targetClass (m : ℕ) : ZMod (8*m) := ↑(2*m+1:ℕ)

theorem target_unit (m : ℕ) : IsUnit (targetClass m) := by
  rw [targetClass,ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right]
  constructor
  · rw [show (8:ℕ)=2^3 by decide]
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : (2*m+1)%2=1))).pow_right _
  have h : (2*m+1).Coprime (2*m) := by
    rw [Nat.coprime_comm,Nat.coprime_self_add_right];simp
  exact h.of_dvd_right (dvd_mul_left ..)

theorem target_symbol (hm : m%8=1) (hp : (p:ZMod (8*m))=targetClass m) :
    p%8=3 ∧ jacobiSym (2*m:ℤ) p = -1 := by
  have he := (ZMod.natCast_eq_natCast_iff p (2*m+1) (8*m)).mp hp
  have ho : p%8=3 := by
    have h : p%8=(2*m+1)%8 := he.of_dvd (dvd_mul_right _ _)
    omega
  have hr := he.of_dvd (show m∣8*m from dvd_mul_left _ _)
  have hc : p%m=1%m := by simpa [Nat.ModEq,Nat.add_mod] using hr
  have h' : (p:ℤ)%m=1%m := by exact_mod_cast hc
  have hodd := Nat.odd_iff.mpr (by omega : p%2=1)
  refine ⟨ho,?_⟩
  rw [jacobiSym.mul_left,jacobiSym.quadratic_reciprocity_one_mod_four
    (by omega : m%4=1) hodd,jacobiSym.mod_left' h',jacobiSym.one_left,mul_one,
    jacobiSym.at_two hodd,ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

theorem forced_ram (hm : m%8=1) (hp : p.Prime) (ha : (p:ZMod (8*m))=targetClass m)
    (hu : 8*n+1=m*r^2) (hx : x∈blocked n p) : p∣8*n+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have he := (mem_filter.mp hx).2
  rw [hu] at he
  have hh : (4*x^2)^2 ≡ 2*m*r^2 [MOD p] := by
    convert he.mul_left 2 using 1 <;> ring
  have hd : (p:ℤ) ∣ (4*(x:ℤ)^2)^2-(2*m:ℤ)*(r:ℤ)^2 := by
    have ht := Nat.modEq_iff_dvd.mp hh.symm
    push_cast at ht
    exact ht
  have h : p∣r := by
    exact_mod_cast (jacobiSym.prime_dvd_of_eq_neg_one (target_symbol hm ha).2 hd).2
  rw [hu]
  exact dvd_mul_of_dvd_right (h.trans (dvd_pow_self _ (by decide : 2≠0))) _

end
end A262954.LogMean

