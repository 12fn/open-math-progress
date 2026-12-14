import Branch3
namespace FourSquareRefinement.Pencil
open Blade

variable {n H : ℕ} {a b c x : ℤ}

lemma reconstruct (hn : (n:ℤ)=a^2+3*b^2) (he : a^2-2*b^2=c^2+2*x^2) :
    Good n := by
  have ha := Boost.paritySquare a
  have hc := Boost.paritySquare c
  obtain ⟨z,hz⟩ : 2 ∣ a+c := by omega
  obtain ⟨w,hw⟩ : 2 ∣ a-c := by omega
  have h1 : a=z+w := by omega
  have h2 : c=z-w := by omega
  rw [h1,h2] at he
  rw [h1] at hn
  apply ofInt |x| (2*|b|) z w (|x|+|b|) (by positivity)
  · rw [sq_abs,mul_pow,sq_abs]; linarith
  rw [add_sq,sq_abs,sq_abs]
  linarith

lemma clearTwo (hr : RNorm 2 H) : ∃ c x : ℤ, (H:ℤ)=c^2+2*x^2 := by
  rcases Nat.eq_zero_or_pos H with h|h
  · subst H; exact ⟨0,0,by decide⟩
  obtain ⟨N,g,rfl,hs⟩ := Nat.sq_mul_squarefree H
  have h1 : RNorm 2 ((g:ℚ)^2) := ⟨g,0,by ring⟩
  have hg := Nat.pos_of_mul_pos_left h
  have hg' : 0<g := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at h
  push_cast at hr
  have h2 := (h1.cancel (by positivity)).mp hr
  have h3 := RNorm.roots (d:=2) hs (by simpa using h2)
  obtain ⟨c,x,he⟩ := rootTwoRep hg (by simpa using h3)
  exact ⟨g*c,g*x,by push_cast; linear_combination (g:ℤ)^2*he⟩

lemma sumIff (he : (H:ℤ)=a^2-2*b^2) :
    (∃ c x : ℤ, (H:ℤ)=c^2+2*x^2) ↔ ∃ u v : ℕ, H=u^2+v^2 := by
  rcases Nat.eq_zero_or_pos H with h|h
  · subst H
    exact iff_of_true ⟨0,0,by decide⟩ ⟨0,0,rfl⟩
  have h2 : RNorm (2*(-1)) H :=
    ⟨a,b,by rw [show (2:ℚ)*(-1)= -2 by norm_num,neg_mul,← sub_eq_add_neg]; exact_mod_cast he.symm⟩
  have h3 := RNorm.switch (by positivity : (H:ℚ)≠0) (by decide : (2:ℚ)≠0)
    (by decide : (-1:ℚ)≠0) h2
  rw [neg_neg] at h3
  constructor
  · rintro ⟨c,x,hc⟩
    have h4 : RNorm 2 H := ⟨c,x,by exact_mod_cast hc.symm⟩
    obtain ⟨u,v,hu⟩ := RNorm.denom (h:=H) (d:=1) (by simpa using h3.mp h4)
    obtain ⟨m,hm,hm'⟩ := hu
    obtain ⟨i,j,hij⟩ := Triple.clear (d:=1) (A:=u) (B:=v) (H:=H)
      (by rw [hm',mul_comm]) hm (.inl rfl)
    refine ⟨i.natAbs,j.natAbs,?_⟩
    apply Int.ofNat_injective
    change (H:ℤ) = ((i.natAbs^2+j.natAbs^2:ℕ):ℤ)
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Int.natAbs_sq,Int.natAbs_sq]
    simpa using hij
  rintro ⟨u,v,he'⟩
  apply clearTwo
  apply h3.mpr
  exact ⟨u,v,by simp [he']⟩

end FourSquareRefinement.Pencil
