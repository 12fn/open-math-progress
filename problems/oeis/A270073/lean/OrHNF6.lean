import OrSpec6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia
variable {A B C d e h m : ℤ}

lemma class_root {E Y t : ℤ} (hd : 0<d) (hc : IsCoprime Y e)
    (he : d*e*m=F (d*E) B C (h*Y+e*t) (d*Y)) :
    d*e ∣ F (d*E) B C h d := by
  have hn : e*m = Y^2*(E*h^2+2*B*h+C*d)+e*(E*t*(2*h*Y+e*t)+2*B*t*Y) := by
    apply mul_left_cancel₀ hd.ne'
    unfold F at he
    linear_combination he
  have hr : e ∣ E*h^2+2*B*h+C*d := by
    apply (hc.symm.pow_right (n:=2)).dvd_of_dvd_mul_left
    exact ⟨m-(E*t*(2*h*Y+e*t)+2*B*t*Y),by linear_combination -hn⟩
  obtain ⟨k,hk⟩ := hr
  exact ⟨k,by unfold F; linear_combination d*hk⟩

lemma class_of (hn : 0<n) (hc : IsCoprime i j) (he : n*m=F A B C i j) :
    ∃ d e h Y t : ℤ, Class n A B C d e h ∧ j=d*Y ∧ i=h*Y+e*t := by
  obtain ⟨d,e,Y,hd,he',hn',hY,hc'⟩ := gcdSplit j n hn
  have hca : IsCoprime d i := by
    obtain ⟨s,t,ht⟩ := hc
    exact ⟨t*Y,s,by rw [hY] at ht; linear_combination ht⟩
  have hdA : d ∣ A := by
    apply (hca.pow_right (n:=2)).dvd_of_dvd_mul_left
    refine ⟨e*m-2*B*i*Y-C*d*Y^2,?_⟩
    rw [hn',hY] at he
    unfold F at he
    linear_combination -he
  obtain ⟨h,hl,hu,t,ht⟩ := Cornacchia.residue he' hc' i
  refine ⟨d,e,h,Y,t,⟨hd,he',hn',hdA,hl,hu,?_⟩,hY,ht⟩
  obtain ⟨E,hE⟩ := hdA
  rw [hE,hn',hY,ht] at he
  rw [hE,hn']
  exact class_root hd hc' he

def value (n : ℤ) (u v : Point) (d e h : ℤ) :=
  compute (e*(u.N/d)) ((u.N/d)*h+u.dot v) (F u.N (u.dot v) v.N h d/n)
    (u.comb v e 0) (u.comb v h d)

lemma span_class {Y t : ℤ} (hj : j=d*Y) (hi : i=h*Y+e*t) (hw : u.comb v i j=w) :
    InSpan (u.comb v e 0) (u.comb v h d) w := by
  refine ⟨t,Y,?_⟩
  rw [← hw,hi,hj]
  simp only [comb]
  congr 1 <;> ring
end FourSquareRefinement.Oriented
