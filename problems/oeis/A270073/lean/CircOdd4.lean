import CircAxis4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma mod_zero (p : ℕ) : modQ p 0=0 := by
  apply Quaternion.ext <;> simp [modQ]

lemma unmod (h : modQ p w=0) : ∃ a : ℍ[ℤ], w=(p:ℤ) • a := by
  obtain ⟨a,ha⟩ := mod_cancel (h.trans (mod_zero p).symm)
  exact ⟨a,by rwa [sub_zero] at ha⟩

lemma nonzero (hf : Squarefree n) (hp : p.Prime) (hw : normSq w=n) : modQ p w≠0 := by
  intro h
  obtain ⟨a,ha⟩ := unmod h
  rw [ha,normSq_smul,sq,← Nat.cast_mul] at hw
  exact hp.not_isUnit (hf p (Int.natCast_dvd_natCast.mp ⟨_,hw.symm⟩))

lemma anis [Fact p.Prime] (h₃ : p%4=3) {x y : ZMod p} (he : x^2+y^2=0) :
    x=0 ∧ y=0 := by
  by_cases hy : y=0
  · simp [hy] at he; exact ⟨he,hy⟩
  exfalso
  apply (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp _ h₃
  refine ⟨x/y,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hy hy)]
  linear_combination -he

lemma basic_axis [Fact p.Prime] {q : ℍ[ZMod p]} (h₃ : p%4=3)
    (h : q≠0) (hn : normSq q=0) : axis 0 q≠0 := by
  intro he
  change q.re^2+q.imI^2=0 at he
  rw [normSq_def',he,zero_add] at hn
  obtain ⟨h₁,h₂⟩ := anis h₃ he
  obtain ⟨h₃',h₄⟩ := anis h₃ hn
  exact h (Quaternion.ext _ _ h₁ h₂ h₃' h₄)

lemma any_odd {F : Type} [Field F] {q : ℍ[F]} (ht : (2:F)≠0)
    (h : q≠0) (hn : normSq q=0) : ∃ i, axis i q≠0 := by
  by_contra! he
  have a : q.re^2+q.imI^2=0 := he 0
  have b : q.re^2+q.imJ^2=0 := he 1
  have c : q.re^2+q.imK^2=0 := he 2
  rw [normSq_def'] at hn
  have hh : 2*q.re^2=0 := by linear_combination a+b+c-hn
  have hr := (mul_eq_zero.mp hh).resolve_left ht
  simp [hr] at a b c
  exact h (Quaternion.ext _ _ (sq_eq_zero_iff.mp hr) a b c)


end FourSquareRefinement.Circle
