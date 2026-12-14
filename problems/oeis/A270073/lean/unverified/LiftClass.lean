import Classes
namespace FourSquareRefinement.Cornacchia

lemma residue {N Y : ℤ} (hN : 0 < N) (hc : IsCoprime Y N) (a : ℤ) :
    ∃ h : ℤ, 0 ≤ h ∧ h < N ∧ ∃ j : ℤ, a=h*Y+N*j := by
  obtain ⟨s,t,he⟩ := hc
  refine ⟨(a*s)%N,Int.emod_nonneg _ hN.ne',Int.emod_lt_of_pos _ hN,a*t+Y*((a*s)/N),?_⟩
  linear_combination -a*he-Y*Int.emod_add_mul_ediv (a*s) N

lemma classRoot {N E B C d h Y j : ℤ} (hd : 0<d) (hc : IsCoprime Y N)
    (he : d*N=F (d*E) B C (h*Y+N*j) (d*Y)) :
    d*N ∣ F (d*E) B C h d := by
  have hn : N = Y^2*(E*h^2+2*B*h+C*d)+N*(E*j*(2*h*Y+N*j)+2*B*j*Y) := by
    apply mul_left_cancel₀ hd.ne'
    unfold F at he
    linear_combination he
  have hr : N ∣ E*h^2+2*B*h+C*d := by
    apply (hc.symm.pow_right (n:=2)).dvd_of_dvd_mul_left
    exact ⟨1-(E*j*(2*h*Y+N*j)+2*B*j*Y),by linear_combination -hn⟩
  obtain ⟨k,hk⟩ := hr
  exact ⟨k,by unfold F; linear_combination d*hk⟩

lemma getClass {n A B C a b : ℤ} (hn : 0<n) (hc : IsCoprime a b) (he : n=F A B C a b) :
    ∃ d N h Y j : ℤ, Class n A B C d N h ∧ b=d*Y ∧ a=h*Y+N*j := by
  obtain ⟨d,N,Y,hd,hN,hN',hY,hc'⟩ := gcdSplit b n hn
  have hca : IsCoprime d a := by
    obtain ⟨s,t,ht⟩ := hc
    exact ⟨t*Y,s,by rw [hY] at ht; linear_combination ht⟩
  have hdA : d ∣ A := by
    apply (hca.pow_right (n:=2)).dvd_of_dvd_mul_left
    refine ⟨N-2*B*a*Y-C*d*Y^2,?_⟩
    rw [hN',hY] at he
    unfold F at he
    linear_combination -he
  obtain ⟨h,hl,hu,j,hj⟩ := residue hN hc' a
  refine ⟨d,N,h,Y,j,⟨hd,hN,hN',hdA,hl,hu,?_⟩,hY,hj⟩
  obtain ⟨E,hE⟩ := hdA
  rw [hE,hN',hY,hj] at he
  rw [hE,hN']
  exact classRoot hd hc' he

end FourSquareRefinement.Cornacchia
