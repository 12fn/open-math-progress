import BoxFinish4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma same_even (q : ℍ[ZMod 2]) (h : ∀ i, axis i q=0) :
    star q * form 2 (table2 none)=0 := by
  have ht : ∀ x y z u : ZMod 2,
      x^2+y^2=0 → x^2+z^2=0 → x^2+u^2=0 →
      (star (⟨x,y,z,u⟩ : ℍ[ZMod 2]) : ℍ[ZMod 2]) * form 2 (table2 none)=0 := by
    intro x y z u a b c
    apply Quaternion.ext <;> simp [form,chart,table2] <;> revert a b c <;> revert u z y x <;> decide
  exact ht q.re q.imI q.imJ q.imK (h 0) (h 1) (h 2)

lemma some_mark (hp : p.Prime) (hd : (p:ℤ) ∣ normSq w) :
    ∃ a : Label p, marked w a := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := mod_null (p:=p) (a:=w) hd
  by_cases ha : ∃ i, axis i (modQ p w)≠0
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨r,u,he,he'⟩ := choose_chart i hn hi
    apply normal he'
    · rw [chart_norm,add_assoc,he,add_neg_cancel]
    · fin_cases i <;> rfl
    fin_cases i <;> simp [chart]
  by_cases ht : p=2
  · subst p; push Not at ha
    exact ⟨table2 none,same_even _ ha⟩
  have hz : modQ p w=0 := by
    by_contra h
    exact ha (any_odd (two_ne hp ht) h hn)
  exact ⟨line hp none,by simp [marked,hz]⟩


end FourSquareRefinement.Circle
