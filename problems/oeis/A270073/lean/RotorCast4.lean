import RotorRank4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}

def modQ (p : ℕ) (a : ℍ[ℤ]) : ℍ[ZMod p] := ⟨a.re,a.imI,a.imJ,a.imK⟩

lemma mod_mul (p : ℕ) (a b : ℍ[ℤ]) : modQ p (a*b)=modQ p a*modQ p b := by
  apply Quaternion.ext <;> first | rw [re_mul] | rw [imI_mul] | rw [imJ_mul] | rw [imK_mul]
  all_goals simp [modQ,re_mul,imI_mul,imJ_mul,imK_mul]

lemma mod_star (p : ℕ) (a : ℍ[ℤ]) : modQ p (star a)=star (modQ p a) := by
  apply Quaternion.ext <;> first | rw [re_star] | rw [imI_star] | rw [imJ_star] | rw [imK_star]
  all_goals simp [modQ]

lemma mod_norm (p : ℕ) (a : ℍ[ℤ]) : normSq (modQ p a)=((normSq a:ℤ):ZMod p) := by
  rw [normSq_def']
  simp [normSq_def',modQ]

lemma mod_null {a : ℍ[ℤ]} (h : (p:ℤ) ∣ normSq a) : normSq (modQ p a)=0 := by
  rw [mod_norm]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h

lemma mod_turn (p : ℕ) (w v a : ℍ[ℤ]) :
    modQ p (turn w v a)=turn (modQ p w) (modQ p v) (modQ p a) := by
  rw [turn,turn,mod_mul,mod_mul,mod_star]

lemma mod_coord (p : ℕ) (a : ℍ[ℤ]) (i : Fin 4) :
    coord (modQ p a) i=((coord a i:ℤ):ZMod p) := by
  fin_cases i <;> rfl

lemma mod_join {a b : ℍ[ℤ]} (hc : n.Coprime m)
    (hn : modQ n a=modQ n b) (hm : modQ m a=modQ m b) :
    modQ (n*m) a=modQ (n*m) b := by
  apply coext
  intro i
  rw [mod_coord,mod_coord]
  apply (ZMod.chineseRemainder hc).injective
  rw [map_intCast,map_intCast]
  apply Prod.ext
  · have hh := congrArg (fun x => coord x i) hn
    rw [mod_coord,mod_coord] at hh
    exact hh
  have hh := congrArg (fun x => coord x i) hm
  rw [mod_coord,mod_coord] at hh
  exact hh

lemma mod_cancel {a b : ℍ[ℤ]} (h : modQ n a=modQ n b) :
    ∃ u : ℍ[ℤ], a-b=(n:ℤ) • u := by
  have hd (i : Fin 4) : (n:ℤ) ∣ coord a i-coord b i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,← mod_coord,← mod_coord,h,sub_self]
  obtain ⟨x,hx⟩ := hd 0
  obtain ⟨y,hy⟩ := hd 1
  obtain ⟨z,hz⟩ := hd 2
  obtain ⟨t,ht⟩ := hd 3
  exact ⟨⟨x,y,z,t⟩,Quaternion.ext _ _ hx hy hz ht⟩


end FourSquareRefinement.Rotor
