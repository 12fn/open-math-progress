import CircOdd4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma even_axis (hf : Squarefree n) (hw : normSq w=n) :
    ∃ i, axis i (modQ 2 w)≠0 := by
  let f := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have h : ∀ x y z u : ZMod 4, f x^2+f y^2=0 → f x^2+f z^2=0 → f x^2+f u^2=0 →
        x^2+y^2+z^2+u^2=0 := by decide
  by_contra! he
  have a : (w.re:ZMod 2)^2+(w.imI:ZMod 2)^2=0 := he 0
  have b : (w.re:ZMod 2)^2+(w.imJ:ZMod 2)^2=0 := he 1
  have c : (w.re:ZMod 2)^2+(w.imK:ZMod 2)^2=0 := he 2
  have hz : (n:ZMod 4)=0 := by
    rw [← Int.cast_natCast,← hw,normSq_def']
    push_cast
    apply h <;> simp only [map_intCast,a,b,c]
  exact Nat.prime_two.not_isUnit (hf 2 ((ZMod.natCast_eq_zero_iff n 4).mp hz))

def allowed (p : ℕ) (i : Fin 3) := p%4=3 → i=0

lemma choose_axis [Fact p.Prime] (hp : p.Prime) (hd : p ∣ n) (hf : Squarefree n)
    (hw : normSq w=n) : ∃ i, allowed p i ∧ axis i (modQ p w)≠0 := by
  have hn := mod_null (p:=p) (a:=w) (by rw [hw]; exact_mod_cast hd)
  have h := nonzero hf hp hw
  by_cases h₃ : p%4=3
  · exact ⟨0,fun _ => rfl,basic_axis h₃ h hn⟩
  have he : ∃ i, axis i (modQ p w)≠0 := by
    by_cases h₂ : p=2
    · subst p; exact even_axis hf hw
    have ht : ¬p ∣ 2 := by
      intro h'
      have := hp.two_le
      have := Nat.le_of_dvd (by decide) h'
      omega
    exact any_odd (by simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp ht)) h hn
  obtain ⟨i,hi⟩ := he
  exact ⟨i,fun e => (h₃ e).elim,hi⟩


end FourSquareRefinement.Circle
