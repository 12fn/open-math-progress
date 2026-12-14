import RotorBridge4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

def nearest (s x : ℤ) := (2*x+s)/(2*s)

lemma nearest_bound (hs : 0<s) (x : ℤ) :
    -s ≤ 2*(x-s*nearest s x) ∧ 2*(x-s*nearest s x) ≤ s := by
  unfold nearest
  have h0 : 0<2*s := by omega
  have hl := Int.emod_nonneg (2*x+s) h0.ne'
  have hu := Int.emod_lt_of_pos (2*x+s) h0
  have he := Int.emod_add_mul_ediv (2*x+s) (2*s)
  constructor <;> linarith

def centerQ (s : ℤ) (t : ℍ[ℤ]) : ℍ[ℤ] :=
  ⟨nearest s t.re,nearest s t.imI,nearest s t.imJ,nearest s t.imK⟩

def remQ (s : ℤ) (t : ℍ[ℤ]) := t-s • centerQ s t

lemma rem_eq (s : ℤ) (t : ℍ[ℤ]) : t=remQ s t+s • centerQ s t := by
  rw [remQ,sub_add_cancel]

lemma rem_lim (hs : 0<s) (t : ℍ[ℤ]) (i : Fin 4) :
    4*(coord (remQ s t) i)^2≤ s^2 := by
  have he (x : ℤ) : 4*(x-s*nearest s x)^2≤ s^2 := by
    obtain ⟨h1,h2⟩ := nearest_bound hs x
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  fin_cases i
  · exact he t.re
  · exact he t.imI
  · exact he t.imJ
  exact he t.imK

lemma sides (hs : 0<s) (t : ℍ[ℤ]) :
    4*(remQ s t).re^2≤ s^2 ∧ 4*(remQ s t).imI^2≤ s^2 ∧
    4*(remQ s t).imJ^2≤ s^2 ∧ 4*(remQ s t).imK^2≤ s^2 :=
  ⟨rem_lim hs t 0,rem_lim hs t 1,rem_lim hs t 2,rem_lim hs t 3⟩

lemma rem_bound (hs : 0<s) (t : ℍ[ℤ]) : normSq (remQ s t)≤ s^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sides hs t
  rw [normSq_def']; linarith


end FourSquareRefinement.Rotor
