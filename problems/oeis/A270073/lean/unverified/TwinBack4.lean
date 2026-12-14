import Twin4
namespace FourSquareRefinement.Twin
variable {n : ℕ} {b Y Z t W : ℤ}

lemma ofEven {x z w : ℤ} (hx : 0≤x) (hb : 0≤b)
    (hn : (n:ℤ)=x^2+(2*b)^2+z^2+w^2) (hs : x*(2*b)+2*z*w=t^2) :
    hit n b (x+b) (z+w) t (z-w) := by
  refine ⟨by linarith,Or.inl ⟨by linarith,?_⟩⟩
  simpa using mul_nonneg hb hx

lemma ofOdds {x y z w : ℤ} (hx : 0≤x) (hy : 0≤y)
    (hb : x+y=2*b) (hY : y-x=2*Y)
    (hn : (n:ℤ)=x^2+y^2+z^2+w^2) (hs : x*y+2*z*w=t^2) :
    hit n b Y (z+w) t (z-w) := by
  have hp := mul_nonneg hx hy
  simp only [show x=b-Y by omega,show y=b+Y by omega] at hn hs hp
  exact ⟨by linarith,Or.inr ⟨by linarith,by linarith⟩⟩

theorem exactHit : Good n ↔ ∃ b Y Z t W, 0≤b ∧ 0≤Y ∧ hit n b Y Z t W := by
  refine ⟨?_,fun ⟨_,_,_,_,_,_,_,h⟩ => good h⟩
  rintro ⟨x,y,z,w,hxy,_,hn,t,ht⟩
  rw [← sq] at ht
  by_cases he : 2 ∣ (y:ℤ)
  · obtain ⟨b,hb⟩ := he
    rw [hb] at hn ht
    have hp : 0≤b := by omega
    exact ⟨_,_,_,_,_,hp,add_nonneg (Int.natCast_nonneg x) hp,
      ofEven (Int.natCast_nonneg x) hp hn ht⟩
  by_cases hf : 2 ∣ (x:ℤ)
  · obtain ⟨b,hb⟩ := hf
    rw [hb,add_comm ((2*b)^2)] at hn
    rw [hb,mul_comm (2*b)] at ht
    have hp : 0≤b := by omega
    exact ⟨_,_,_,_,_,hp,add_nonneg (Int.natCast_nonneg y) hp,
      ofEven (Int.natCast_nonneg y) hp hn ht⟩
  obtain ⟨b,hb⟩ : 2 ∣ (x:ℤ)+y := by omega
  obtain ⟨Y,hY⟩ : 2 ∣ (y:ℤ)-x := by omega
  exact ⟨b,Y,_,_,_,by omega,by omega,ofOdds (by positivity) (by positivity) hb hY hn ht⟩

lemma bounds (h : hit n b Y Z t W) :
    2*b^2≤(n:ℤ) ∧ t^2+b^2≤(n:ℤ) ∧ Y^2+Z^2≤2*(n:ℤ) ∧
    ((n:ℤ)-3*b^2<0 → Y^2≤b^2) := by
  obtain ⟨h1,h2⟩ := h
  rcases h2 with ⟨h2,hp⟩|⟨h2,hp⟩
  · have hu : 0≤(n:ℤ)-3*b^2 := by rw [← h2]; positivity
    exact ⟨by nlinarith,by nlinarith [sq_nonneg (Y-2*b)],by nlinarith [sq_nonneg (Y-2*b)],
      fun he => (not_lt.mpr hu he).elim⟩
  exact ⟨by nlinarith [sq_nonneg Z],by nlinarith,by nlinarith,fun _ => hp⟩

end FourSquareRefinement.Twin
