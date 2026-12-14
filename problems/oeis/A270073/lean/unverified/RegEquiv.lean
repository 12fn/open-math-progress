import RegPrime
namespace FourSquareRefinement.Blade

variable {n : ℕ} {b : Bool} {r s : ℤ} {f : Spin}

noncomputable def Regular.axisDir (h : Regular b f) := Classical.choose (direction b h.1.posWt)
noncomputable def Regular.unitR (h : Regular b f) := Classical.choose (h.origin 1 0)
noncomputable def Regular.unitS (h : Regular b f) := Classical.choose (h.origin 0 1)
noncomputable def Regular.base (h : Regular b f) (r s : ℤ) :=
  step (mul h.unitR r) h.unitS s

lemma Regular.baseOn (h : Regular b f) (r s : ℤ) : On b r s f (h.base r s) := by
  have hr : On b 1 0 f h.unitR := Classical.choose_spec (h.origin 1 0)
  have hs : On b 0 1 f h.unitS := Classical.choose_spec (h.origin 0 1)
  have hz : On b 0 0 f (mul f 0) := by
    cases b <;> simp [On,Inc,coords,row,grid,plus,minus,frame,mul]
  have h1 : On b r 0 f (mul h.unitR r) := by
    simpa [step,Spin.addMul,mul] using hz.mixOn hr r
  simpa [base] using h1.mixOn hs s

def RegularSearch (n : ℕ) (b : Bool) (r s : ℤ) :=
  ∃ (f : Spin) (h : Regular b f), wt f^2 ≤ cap b*n ∧
    ellipse n b (h.base r s) h.axisDir

lemma regularIff (hn : n.Prime) (h : 768<n) (he : |r^2+signs b*s^2|=(n:ℤ)) :
    FromLine n b r s ↔ RegularSearch n b r s := by
  constructor
  · rintro ⟨g,hg,hw,p,hp,hr⟩
    obtain ⟨f,hf,hl,ht⟩ := normalize hg hp
    have hb := (pow_le_pow_left₀ hf.posWt.le hl 2).trans hw
    have hf' := isRegular hn h he hf hb ht
    exact ⟨f,hf',hb,(ellipseFixed hf.posWt (Classical.choose_spec (direction b hf.posWt))
      (hf'.baseOn r s)).mpr ⟨p,ht,hr⟩⟩
  rintro ⟨f,hf,hw,hq⟩
  exact ⟨f,hf.1.posWt,hw,(ellipseFixed hf.1.posWt
    (Classical.choose_spec (direction b hf.1.posWt)) (hf.baseOn r s)).mp hq⟩

theorem primePlus (hn : n.Prime) (h : 768<n) (he : (n:ℤ)=r^2+6*s^2) :
    Good n ↔ RegularSearch n true r s :=
  (plusIff hn.pos he).trans (regularIff hn h (by simp [signs,← he]))

theorem primeMinus (hn : n.Prime) (h : 768<n) (he : (n:ℤ)=6*s^2-r^2)
    (hb : r^2 ≤ 4*s^2) : Good n ↔ RegularSearch n false r s :=
  (minusIff hn.pos he hb).trans (regularIff hn h (by
    rw [show r^2+signs false*s^2=-(n:ℤ) by simp only [signs,he,if_false,Bool.false_eq_true]; ring,
      abs_neg,abs_of_nonneg (by omega : (0:ℤ)≤n)]))

end FourSquareRefinement.Blade
#print axioms FourSquareRefinement.Blade.primePlus
#print axioms FourSquareRefinement.Blade.primeMinus
