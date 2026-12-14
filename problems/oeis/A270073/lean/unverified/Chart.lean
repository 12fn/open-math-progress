import Gaussian
namespace FourSquareRefinement.Sieve
open Finset
variable {p : ℕ} [Fact p.Prime]

def chooseSign (b : Bool) (w : ℤ) := if b then w else -w

lemma decompose {q : ℕ} (hq : q.Prime) {x y u w : ℤ}
    (he : (q:ℤ)=u^2+w^2) (hd : (q:ℤ) ∣ x^2+y^2) :
    ∃ b : Bool, ∃ c e : ℤ, x=u*c-chooseSign b w*e ∧
    y=chooseSign b w*c+u*e ∧ x^2+y^2=q*(c^2+e^2) := by
  have hp := Nat.prime_iff_prime_int.mp hq
  obtain ⟨s,hs⟩ := hd
  have ht : (q:ℤ) ∣ (x*u+y*w)*(x*u+y*(-w)) := by
    refine ⟨x^2-s*w^2,?_⟩
    linear_combination -x^2*he-w^2*hs
  rcases hp.dvd_or_dvd ht with h|h
  · exact ⟨true,divide hq he h⟩
  · exact ⟨false,divide (w:= -w) hq (by rwa [neg_sq]) h⟩

noncomputable def interval (L : ℕ) := Icc (-(L.sqrt:ℤ)) (L.sqrt:ℤ)

lemma interval_mem {L : ℕ} {x : ℤ} (h : x^2 ≤ L) : x ∈ interval L := by
  have ht : x.natAbs^2 ≤ L := by
    have hh : (x.natAbs:ℤ)^2 ≤ L := by rwa [Int.natCast_natAbs,sq_abs]
    exact_mod_cast hh
  have hl : x.natAbs ≤ L.sqrt := Nat.le_sqrt.mpr (by rwa [← sq])
  rw [interval,mem_Icc]; omega

noncomputable def chart (p : ℕ) [Fact p.Prime] (q L : ℕ) : Finset (ZMod p) :=
  (univ ×ˢ (interval L ×ˢ interval L)).image fun a : Bool × ℤ × ℤ =>
    let u := (generator q).1
    let w := chooseSign a.1 (generator q).2
    ((u*a.2.1-w*a.2.2:ℤ):ZMod p)/((w*a.2.1+u*a.2.2:ℤ):ZMod p)

lemma chart_bound (p : ℕ) [Fact p.Prime] (q L : ℕ) (hL : 0<L) :
    #(chart p q L) ≤ 18*L := by
  refine le_trans card_image_le ?_
  rw [card_product,card_product,card_univ,Fintype.card_bool]
  have hc : #(interval L) = 2*L.sqrt+1 := by rw [interval,Int.card_Icc]; omega
  rw [hc]
  have hs := Nat.sqrt_pos.mpr hL
  nlinarith [Nat.sqrt_le L,show 1 ≤ L.sqrt by omega]

end FourSquareRefinement.Sieve
