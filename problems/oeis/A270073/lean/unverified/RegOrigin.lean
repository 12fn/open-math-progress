import TwistReg
namespace FourSquareRefinement.Blade
variable {b : Bool} {f : Spin}

lemma Primitive.posWt (hf : Primitive f) : 0 < wt f := by
  obtain ⟨x,y,z,w,h⟩ := hf
  by_contra! hl
  unfold wt at hl
  have ha : f.a=0 := by nlinarith
  have hb : f.b=0 := by nlinarith
  have hc : f.c=0 := by nlinarith
  have hd : f.d=0 := by nlinarith
  simp [ha,hb,hc,hd] at h

lemma notTwo {p : ℕ} (hp : 3 < p) : ¬(p:ℤ) ∣ 2 :=
  fun h => by have := Int.le_of_dvd (by decide : (0:ℤ)<2) h; omega

theorem Regular.origin (hf : Regular b f) (r s : ℤ) : ∃ p, On b r s f p := by
  obtain ⟨m,hm,ho,hdiv⟩ := generator hf.1.posWt b r s
  suffices he : m=1 by simpa [Origin,he] using ho
  by_contra hne
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
  have h : ∀ k : ℤ, Origin b r s f k → (p:ℤ) ∣ k :=
    fun k hk => dvd_trans (by exact_mod_cast hd : (p:ℤ) ∣ m) (hdiv k hk)
  rcases le_or_gt p 3 with hl|hl
  · exact smallReg hp hl hf.1 h
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hu : ¬(p:ℤ) ∣ 4 := by
    rw [show (4:ℤ)=2^2 by decide]
    exact fun he => notTwo hl (hpr.dvd_of_dvd_pow he)
  apply hf.2 p hp hl _ _ (h _ (originU _ _ _ _)) (h _ (originV _ _ _ _))
  · apply (hpr.dvd_or_dvd (h (4*(axis (signs b) f).A) _)).resolve_left hu
    exact ⟨_,by rw [mul_assoc,mul_assoc]; exact (firstChart _ _ _ _).rawOn⟩
  · apply (hpr.dvd_or_dvd (h (4*(axis (signs b) f).E) _)).resolve_left hu
    exact ⟨_,by rw [mul_assoc,mul_assoc]; exact (secondChart _ _ _ _).rawOn⟩

end FourSquareRefinement.Blade
