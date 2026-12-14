import StrictZero5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma strict_wide (x y : ℤ) (h : f.Produces g v) (hx : 0<v.x) (hy : 0≤v.y) (hz : v.z≠0)
    (R D : ℤ) (hr : R≠0) (hd : 0≤D) :
    ∃ u t : Spin, u.Produces t v ∧ pivot u≠0 ∧ D*|pivot u|<u.c^2 ∧
      ∀ q : ℕ, (q:ℤ) ∣ R → obstruction q u x y → obstruction q f x y := by
  obtain ⟨c,a,⟨j,hj⟩,⟨i,hi⟩,hne,he⟩ := strict_close f.a f.c hx hy (mul_ne_zero hr hz) hd
  obtain ⟨r,s,hr',hs',ha,hc⟩ := mix h R i j
  rw [← hi,show f.a+(a-f.a)=a by ring] at ha
  rw [← hj,show f.c+(c-f.c)=c by ring] at hc
  obtain ⟨u,t,hu,d,heq⟩ := normalize h r s
  refine ⟨u,t,hu,?_,?_,?_⟩
  · intro hm
    have ht := (coords (kernel hu)).1
    rw [hm,zero_mul] at ht
    have hl : Sector.left (Clifford.scale d u) v.x v.y=0 := by
      rw [show Sector.left (Clifford.scale d u) v.x v.y=d^2*Sector.left u v.x v.y by
        unfold Sector.left Clifford.scale;dsimp;ring,← ht,mul_zero]
    rw [← heq,Sector.left,ha,hc] at hl
    linarith
  · have hh : D*|Sector.left (Clifford.scale d u) v.x v.y|<(Clifford.scale d u).c^2 := by
      rw [← heq,Sector.left,ha,hc,mul_comm _ v.y,mul_comm _ v.x]
      exact he
    have hw := shrink hh
    rw [← (coords (kernel hu)).1,abs_mul] at hw
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hd) hw
    have h₁ : 1≤|v.z| := by have := abs_pos.mpr hz;omega
    exact le_mul_of_one_le_right (abs_nonneg _) h₁
  intro q hd' hb
  have hb' := test_scale hb d
  rw [← heq] at hb'
  exact (test_mix (hd'.trans hr') (hd'.trans hs')) hb'

end FourSquareRefinement.Avoid
