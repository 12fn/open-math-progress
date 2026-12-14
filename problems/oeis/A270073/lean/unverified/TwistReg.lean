import AxisReg
namespace FourSquareRefinement.Blade
variable {b : Bool} {f : Spin} {r s : ℤ}

lemma twistReg {k h x y j : ℤ} (hh : h≠0) (he : signs b=k*h)
    (ha : f.a=k*x) (hc : f.c=k*y)
    (ho : Origin b (-r) (-s) ⟨h*f.b,-x,-h*f.d,y⟩ j) :
    Origin b r s f j := by
  obtain ⟨p,hp⟩ := ho
  refine ⟨p,?_⟩
  simp only [On,Inc,coords,ha,hc,he] at hp ⊢
  obtain ⟨h1,h2,h3,h4⟩ := hp
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination k*h2
  · apply mul_left_cancel₀ hh
    linear_combination -h1
  · linear_combination -k*h4
  · apply mul_left_cancel₀ hh
    linear_combination h3

lemma signFactor {p : ℕ} (hp : p.Prime) (hle : p ≤ 3) (b : Bool) :
    ∃ h : ℤ, signs b=p*h ∧ ¬(p:ℤ) ∣ h := by
  have := hp.two_le
  have h : p=2 ∨ p=3 := by omega
  rcases h with rfl|rfl <;> cases b
  · exact ⟨-3,by decide⟩
  · exact ⟨3,by decide⟩
  · exact ⟨-2,by decide⟩
  · exact ⟨2,by decide⟩

lemma smallReg {p : ℕ} (hp : p.Prime) (hle : p ≤ 3) (hf : Primitive f)
    (h : ∀ k : ℤ, Origin b r s f k → (p:ℤ) ∣ k) : False := by
  obtain ⟨j,he,hj⟩ := signFactor hp hle b
  have hd : (p:ℤ) ∣ signs b := ⟨_,he⟩
  have h0 : j≠0 := fun h => hj (h.symm ▸ dvd_zero _)
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hs (a c : ℤ) (hu : (p:ℤ) ∣ a^2+signs b*c^2) : (p:ℤ) ∣ a :=
    hpr.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_of_dvd_left hd (c^2))).mp hu)
  have ha := hs f.a f.b (h _ (originU _ _ _ _))
  have hc := hs f.c f.d (h _ (originV _ _ _ _))
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hc
  refine noCommon hf hp ⟨x,hx⟩ ?_ ⟨y,hy⟩ ?_
  · exact (hpr.dvd_or_dvd (hs (j*f.b) (-x)
      (h _ (twistReg h0 he hx hy (originU _ _ _ _))))).resolve_left hj
  exact (hpr.dvd_or_dvd (hs (-j*f.d) y
    (h _ (twistReg h0 he hx hy (originV _ _ _ _))))).resolve_left
      (by simpa using hj)

end FourSquareRefinement.Blade
