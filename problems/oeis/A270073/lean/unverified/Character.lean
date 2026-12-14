import NormSeven
namespace FourSquareRefinement.Seven

lemma leftSquare {n : ℕ} (hs : Squarefree n) {x a b v : ℤ}
    (hx : 0<x) (hn : (n:ℤ)=2*x^2-(a-b)^2) (he : x^2=a^2+b^2+7*v^2) :
    IsSquare ((x+a:ℤ):ZMod 7) := by
  have hp : 0 ≤ x+a := by
    by_contra! h
    nlinarith [sq_nonneg b,sq_nonneg v]
  apply normSquare (x+a) (x-a) b v hp (by linarith)
  intro q hq hns h₁ h₂ hb _
  have hp' := Nat.prime_iff_prime_int.mp hq
  have ho : ¬ (q:ℤ) ∣ 2 := by
    intro hd
    have hd' : q ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd' with h|h
    · exact hq.ne_one h
    · exact (inert hq hns).1 h
  have hdx : (q:ℤ) ∣ x := by
    have ht : (q:ℤ) ∣ 2*x := by rw [show 2*x=x+a+(x-a) by ring]; exact dvd_add h₁ h₂
    exact (hp'.dvd_or_dvd ht).resolve_left ho
  have hda : (q:ℤ) ∣ a := by simpa using dvd_sub h₁ hdx
  apply hq.not_isUnit
  apply hs
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul,← sq,hn]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdx 2) _)
    (pow_dvd_pow_of_dvd (dvd_sub hda hb) 2)

def Hit (z : ZMod 7) := z=1 ∨ z=2 ∨ z=4

lemma exclude (x a b : ZMod 7) (h : x^2=a^2+b^2)
    (h₁ : IsSquare (x+a)) (h₂ : IsSquare (x-b)) : ¬Hit (x+2*(a-b)) := by
  have hs : ∀ z : ZMod 7, z*z=0 ∨ Hit (z*z) := by unfold Hit; decide
  have ht : ∀ u v w : ZMod 7, u^2=v^2+w^2 → u+v=0 ∨ Hit (u+v) →
      u-w=0 ∨ Hit (u-w) → ¬Hit (u+2*(v-w)) := by unfold Hit; decide
  obtain ⟨r,hr⟩ := h₁
  obtain ⟨s,hs'⟩ := h₂
  exact ht x a b h (by rw [hr]; exact hs r) (by rw [hs']; exact hs s)

lemma principalExcludes {n : ℕ} (hs : Squarefree n) {x y u v : ℤ}
    (hx : 0<x) (hn : (n:ℤ)=2*x^2-y^2) (he : (n:ℤ)=u^2+14*v^2) :
    ¬Hit ((x+2*y:ℤ):ZMod 7) := by
  have hpar : 2 ∣ u-y := by
    have he' := congrArg (fun z : ℤ => (z:ZMod 2)) (hn.symm.trans he)
    push_cast at he'
    have h : ∀ x y u v : ZMod 2, 2*x^2-y^2=u^2+14*v^2 → u-y=0 := by decide
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u-y) 2).mp
    push_cast
    exact h _ _ _ _ he'
  obtain ⟨b,hb⟩ := hpar
  let a := y+b
  have ha : a-b=y := by unfold a; ring
  have h₁ : x^2=a^2+b^2+7*v^2 := by
    rw [show u=y+2*b by omega] at he
    unfold a
    linarith
  have hn' : (n:ℤ)=2*x^2-(a-b)^2 := by rwa [ha]
  have h₂ := leftSquare hs hx hn' h₁
  have h₃ := leftSquare (a:= -b) (b:= -a) (v:=v) hs hx
    (by rwa [show -b - -a = a-b by ring]) (by linarith)
  have h₄ := congrArg (fun z : ℤ => (z:ZMod 7)) h₁
  rw [← ha]
  push_cast at h₂ h₃ h₄ ⊢
  rw [show (7:ZMod 7)=0 by decide,zero_mul,add_zero] at h₄
  exact exclude _ _ _ h₄ h₂ (by simpa [sub_eq_add_neg] using h₃)

end FourSquareRefinement.Seven
