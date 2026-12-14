import NegPell
namespace FourSquareRefinement.Boost

variable {d e M L : ℤ}

def Pairing (d e M L : ℤ) :=
  ∃ g h k t : ℤ, M=d*g*h+e*k*t ∧ L=g*t-k*h

def ShortDiv (d e M L : ℤ) :=
  ∃ g k D : ℤ, D=d*g^2+e*k^2 ∧ 0 < D ∧ D^2 ≤ M^2+d*e*L^2 ∧
    D ∣ M^2+d*e*L^2 ∧ D ∣ M*g-e*k*L ∧ D ∣ M*k+d*g*L

lemma recoverPair (hs : ShortDiv d e M L) : Pairing d e M L := by
  obtain ⟨g,k,D,rfl,hD,_,_,⟨h,hh⟩,⟨t,ht⟩⟩ := hs
  refine ⟨g,h,k,t,?_,?_⟩
  · apply mul_left_cancel₀ hD.ne'
    linear_combination d*g*hh+e*k*ht
  · apply mul_left_cancel₀ hD.ne'
    linear_combination -k*hh+g*ht

lemma pairSmaller {g k h t : ℤ} (hm : M=d*g*h+e*k*t) (hl : L=g*t-k*h)
    (hd : 0 < d) (he : 0 < e) (hM : M≠0) (hc : d*g^2+e*k^2 ≤ d*h^2+e*t^2) :
    ShortDiv d e M L := by
  have hD : 0 < d*g^2+e*k^2 := by
    by_cases hg : g=0
    · have hk : k≠0 := by rintro rfl; simp [hg,hM] at hm
      positivity
    positivity
  subst M L
  have hf : (d*g*h+e*k*t)^2+d*e*(g*t-k*h)^2=(d*g^2+e*k^2)*(d*h^2+e*t^2) := by ring
  refine ⟨g,k,_,rfl,hD,?_,⟨_,hf⟩,⟨h,by ring⟩,⟨t,by ring⟩⟩
  rw [hf,sq (d*g^2+e*k^2)]
  exact mul_le_mul_of_nonneg_left hc hD.le

theorem pairIff (hd : 0 < d) (he : 0 < e) (hM : M≠0) :
    Pairing d e M L ↔ ShortDiv d e M L := by
  refine ⟨?_,recoverPair⟩
  rintro ⟨g,h,k,t,hm,hl⟩
  rcases le_total (d*g^2+e*k^2) (d*h^2+e*t^2) with hc|hc
  · exact pairSmaller hm hl hd he hM hc
  exact pairSmaller (g:=h) (h:=g) (k:=-t) (t:=-k)
    (by rw [hm]; ring) (by rw [hl]; ring) hd he hM (by simpa only [neg_sq])

end FourSquareRefinement.Boost
