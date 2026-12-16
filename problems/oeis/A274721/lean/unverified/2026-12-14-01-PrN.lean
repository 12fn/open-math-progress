import Check9
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

variable {a b w : ℕ}

def pair (h : a+p+w ≤ l) (i : Fin w × Bool) : Fin l :=
  ⟨a+i.1.val+(if i.2 then p else 0),by split <;> omega⟩

theorem pair_inj (h : a+p+w ≤ l) (hw : w ≤ p) : Function.Injective (pair h) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have t := congrArg Fin.val e
  cases u <;> cases v <;> simp [pair] at t ⊢ <;> first | exact Fin.ext (by omega) | omega

abbrev Four (w : ℕ) := (Fin w × Bool) ⊕ (Fin w × Bool)

def quad (ha : a+p+w ≤ l) (hb : b+p+w ≤ l) : Four w → Col l :=
  Sum.map (pair ha) (pair hb)

theorem quad_inj (ha : a+p+w ≤ l) (hb : b+p+w ≤ l) (hw : w ≤ p) :
    Function.Injective (quad ha hb) := by
  intro i j eq
  cases i <;> cases j <;> simp [quad] at eq ⊢
  · exact pair_inj ha hw eq
  · exact pair_inj hb hw eq

theorem quad_mod (ha : a+p+w ≤ l) (hb : b+p+w ≤ l) (e : a+2*p = n+b) (i : Four w) :
    ∃ j : Fin w, exponent n (quad ha hb i) % p = (a+j.val) % p := by
  rcases i with ⟨i,u⟩|⟨i,u⟩
  · refine ⟨i,?_⟩
    cases u <;> simp [quad,exponent,pair]
  · refine ⟨i,?_⟩
    cases u
    · change (n+(b+i.val+0))%p = _
      rw [show n+(b+i.val+0) = a+i.val+p+p by omega,Nat.add_mod_right,Nat.add_mod_right]
    · change (n+(b+i.val+p))%p = _
      rw [show n+(b+i.val+p) = a+i.val+p+p+p by omega,Nat.add_mod_right,
        Nat.add_mod_right,Nat.add_mod_right]

end
end OMA.A274721.Interpolation.PrimeFactor
