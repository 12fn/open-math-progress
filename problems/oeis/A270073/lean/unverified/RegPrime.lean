import RegCommon
namespace FourSquareRefinement.Blade

variable {n : ℕ} {b : Bool} {r s : ℤ} {f : Spin} {p : Frame}

lemma normalize (hf : 0 < wt f) (ht : test b r s f p) :
    ∃ g, Primitive g ∧ wt g ≤ wt f ∧ test b r s g p := by
  obtain ⟨g,hg,k,hk⟩ := splitFour f
  subst f
  have hh : wt (mul g k)=k^2*wt g := by simp only [wt,mul]; ring
  rw [hh] at hf ⊢
  have h0 : k≠0 := by intro h; simp [h] at hf
  refine ⟨g,hg,le_mul_of_one_le_left hg.posWt.le (by
    have := sq_pos_of_ne_zero h0; omega),?_⟩
  simp only [test,Inc,mul] at ht ⊢
  obtain ⟨h1,h2,h3,h4⟩ := ht
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4

lemma isRegular (hn : n.Prime) (h : 768<n) (he : |r^2+signs b*s^2|=(n:ℤ))
    (hf : Primitive f) (hw : wt f^2 ≤ cap b*n) (ht : test b r s f p) :
    Regular b f := by
  refine ⟨hf,?_⟩
  intro q hq hl ha hE hu hv
  have hd := common hq hl hf ht ha hE hu hv
  have hd' : (q:ℤ) ∣ (n:ℤ) := by
    rw [← he]
    rcases abs_choice (r^2+signs b*s^2) with ha|ha <;> rw [ha]
    · exact hd
    exact dvd_neg.mpr hd
  have hq' := (Nat.prime_dvd_prime_iff_eq hq hn).mp (by exact_mod_cast hd')
  subst q
  have hc : cap b ≤ 768 := by cases b <;> decide
  have hlt : cap b < (n:ℤ) := by omega
  have hm := commonBound hf.posWt hu hv
  nlinarith [mul_lt_mul_of_pos_right hlt (by omega : (0:ℤ)<n)]

end FourSquareRefinement.Blade
