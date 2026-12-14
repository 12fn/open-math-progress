import SmallSpin
namespace FourSquareRefinement.Spin

def K (f : Spin) : ℤ :=
  4*f.a^4+f.b^4+4*f.c^4+f.d^4+4*(f.a*f.b-f.c*f.d)^2+(f.a*f.b+f.c*f.d)^2

lemma Kbound (f : Spin) : 8*f.K ≤ 9*f.H^2 := by
  have he : 9*f.H^2-8*f.K =
      (2*f.a^2-f.b^2)^2+(2*f.c^2-f.d^2)^2+2*(2*f.a^2+f.b^2)*(2*f.c^2+f.d^2)+
      (8*f.a*f.c+3*f.b*f.d)^2+7*f.b^2*f.d^2+32*f.a^2*f.d^2+32*f.b^2*f.c^2 := by
    simp only [K,H]; ring
  apply sub_nonneg.mp
  rw [he]
  positivity

lemma Kpos {f : Spin} (h : 0 < f.H) : 0 < f.K := by
  by_cases ha : f.a=0
  · by_cases hb : f.b=0
    · by_cases hc : f.c=0
      · have hd : f.d ≠ 0 := by
          intro hd
          simp [H,ha,hb,hc,hd] at h
        unfold K; positivity
      unfold K; positivity
    unfold K; positivity
  unfold K; positivity

lemma Kmod (f : Spin) (hd : 3 ∣ f.K) :
    3 ∣ f.a ∧ 3 ∣ f.b ∧ 3 ∣ f.c ∧ 3 ∣ f.d := by
  have he : ∀ a b c d : ZMod 3,
      4*a^4+b^4+4*c^4+d^4+4*(a*b-c*d)^2+(a*b+c*d)^2=0 →
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by decide
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd f.K 3).mpr hd
  unfold K at hh
  push_cast at hh
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using he _ _ _ _ hh

lemma dual (f : Spin) :
    ∃ h j : Spin, f.omegaPair h=0 ∧ f.omegaPair j=0 ∧ h.omegaPair j=1 := by
  obtain ⟨A,a,b,x,y,ha,hb,he⟩ := splitPair f.a f.b
  obtain ⟨C,c,d,z,w,hc,hd,hg⟩ := splitPair f.c f.d
  obtain ⟨m,P,Q,R,S,hP,hQ,hi⟩ := splitPair A C
  refine ⟨⟨-S*a,-S*b,R*c,R*d⟩,⟨Q*y,-Q*x,-P*w,P*z⟩,?_,?_,?_⟩
  · simp only [omegaPair,ha,hb,hc,hd]; ring
  · simp only [omegaPair,ha,hb,hc,hd,hP,hQ]
    linear_combination m*P*Q*(hg-he)
  · simp only [omegaPair]
    linear_combination S*Q*he+R*P*hg+hi

lemma dualEven (f : Spin) :
    ∃ h j : Spin, f.omegaPair h=0 ∧ f.omegaPair j=0 ∧ h.omegaPair j=2 ∧
      2 ∣ f.W h ∧ 2 ∣ f.W j := by
  obtain ⟨h,j,hh,hj,hp⟩ := dual f
  have hal : 2 ∣ f.W h ∨ 2 ∣ f.W j ∨ 2 ∣ f.W h-f.W j := by omega
  simp only [omegaPair,W] at hh hj hp hal
  rcases hal with he|he|he
  · refine ⟨h,j.addMul h 2 0,hh,?_,?_,he,?_⟩
    · simp only [omegaPair,addMul]; linear_combination 2*hj
    · simp only [omegaPair,addMul]; linear_combination 2*hp
    · exact ⟨f.W j,by simp only [W,addMul]; ring⟩
  · refine ⟨h.addMul j 2 0,j,?_,hj,?_,?_,he⟩
    · simp only [omegaPair,addMul]; linear_combination 2*hh
    · simp only [omegaPair,addMul]; linear_combination 2*hp
    · exact ⟨f.W h,by simp only [W,addMul]; ring⟩
  · refine ⟨h.addMul j 1 (-1),j.addMul h 2 0,?_,?_,?_,?_,?_⟩
    · simp only [omegaPair,addMul]; linear_combination hh-hj
    · simp only [omegaPair,addMul]; linear_combination 2*hj
    · simp only [omegaPair,addMul]; linear_combination 2*hp
    · convert he using 1
      simp only [W,addMul]; ring
    · exact ⟨f.W j,by simp only [W,addMul]; ring⟩
end FourSquareRefinement.Spin
