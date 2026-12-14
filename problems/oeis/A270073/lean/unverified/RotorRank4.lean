import RotorBase4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}

variable {R : Type} [Field R]

lemma oneCoordinate (h2 : (2:R)≠0) {w v : ℍ[R]} (hw : normSq w=0) (hv : normSq v=0) :
    ∃ i : Fin 4, ∀ a b : ℍ[R],
      coord (turn w v a) i=coord (turn w v b) i → turn w v a=turn w v b := by
  by_cases he : ∀ a i, coord (turn w v a) i=0
  · exact ⟨0,fun a b _ => coext (fun i => (he a i).trans (he b i).symm)⟩
  push Not at he
  obtain ⟨t,i,h⟩ := he
  refine ⟨i,fun a b hh => coext (fun j => ?_)⟩
  have rel (u : ℍ[R]) :
      coord (turn w v t) i*coord (turn w v u) j =
      coord (turn w v t) j*coord (turn w v u) i := by
    obtain ⟨h₁,h₂⟩ := null_products hw hv t u
    exact sub_eq_zero.mp ((mul_eq_zero.mp (twice_minors h₁ h₂ i j)).resolve_left h2)
  apply mul_left_cancel₀ h
  rw [rel,rel,hh]

lemma twoProduct {u v : ℍ[ZMod 2]} (hu : normSq u=0) (hv : normSq v=0) :
    (u*v).imI=(u*v).re ∧ (u*v).imJ=(u*v).re ∧ (u*v).imK=(u*v).re := by
  rw [normSq_def'] at hu hv
  rw [imI_mul,imJ_mul,imK_mul,re_mul]
  have he : ∀ a b c d e f g h : ZMod 2, a^2+b^2+c^2+d^2=0 → e^2+f^2+g^2+h^2=0 →
      a*f+b*e+c*h-d*g=a*e-b*f-c*g-d*h ∧
      a*g-b*h+c*e+d*f=a*e-b*f-c*g-d*h ∧
      a*h+b*g-c*f+d*e=a*e-b*f-c*g-d*h := by decide
  exact he _ _ _ _ _ _ _ _ hu hv

lemma rank (hp : p.Prime) {w v : ℍ[ZMod p]} (hw : normSq w=0) (hv : normSq v=0) :
    ∃ i : Fin 4, ∀ a b : ℍ[ZMod p],
      coord (turn w v a) i=coord (turn w v b) i → turn w v a=turn w v b := by
  by_cases h : p=2
  · subst p
    have he (a : ℍ[ZMod 2]) := twoProduct (u:=star w*a) (v:=v)
      (by rw [map_mul,normSq_star,hw,zero_mul]) hv
    refine ⟨0,?_⟩
    intro a b hh
    change (star w*a*v).re=(star w*b*v).re at hh
    exact Quaternion.ext _ _ hh ((he a).1.trans (hh.trans (he b).1.symm))
      ((he a).2.1.trans (hh.trans (he b).2.1.symm))
      ((he a).2.2.trans (hh.trans (he b).2.2.symm))
  have : Fact p.Prime := ⟨hp⟩
  have hn : (2:ZMod p)≠0 := by
    have hq : ¬p ∣ 2 := by have := hp.two_le; intro h'; have := Nat.le_of_dvd (by decide) h'; omega
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hq)
  exact oneCoordinate hn hw hv


end FourSquareRefinement.Rotor
