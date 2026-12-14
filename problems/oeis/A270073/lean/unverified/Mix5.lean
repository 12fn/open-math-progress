import Unimod5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

open Clifford

lemma bad_scale (h : bad q f) (d : ℤ) : bad q (Clifford.scale d f) := by
  have ha : A (Clifford.scale d f)=d^4*A f := by unfold A pivot Clifford.scale;dsimp;ring
  have hc : C (Clifford.scale d f)=d^4*C f := by unfold C pivot Clifford.scale;dsimp;ring
  have hm : pivot (Clifford.scale d f)=d^2*pivot f := by unfold pivot Clifford.scale;dsimp;ring
  rw [bad,ha,hc,hm]
  exact ⟨dvd_mul_of_dvd_right h.1 _,dvd_mul_of_dvd_right h.2.1 _,
    dvd_mul_of_dvd_right h.2.2 _⟩

lemma bad_mix {a b : ℤ} (ha : (q:ℤ) ∣ a-1) (hb : (q:ℤ) ∣ b) :
    bad q (f.addMul g a b) ↔ bad q f := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  push_cast at ha
  have he := sub_eq_zero.mp ha
  simp only [bad,← ZMod.intCast_zmod_eq_zero_iff_dvd,A,C,pivot,addMul]
  push_cast
  simp [he,hb]

lemma normalize (h : f.Produces g v) (r s : ℤ) :
    ∃ u t : Spin, u.Produces t v ∧ ∃ d : ℤ, f.addMul g r s=Clifford.scale d u := by
  obtain ⟨d,a,b,i,j,rfl,rfl,he⟩ := splitPair r s
  refine ⟨_,_,extend h he,d,?_⟩
  simp only [addMul,Clifford.scale,Spin.mk.injEq]
  and_intros <;> ring

lemma shrink {x y B : ℤ} (h : B*|Sector.left (Clifford.scale k f) x y|<(Clifford.scale k f).c^2) :
    B*|Sector.left f x y|<f.c^2 := by
  have he : Sector.left (Clifford.scale k f) x y=k^2*Sector.left f x y := by unfold Sector.left Clifford.scale;dsimp;ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg k),mul_left_comm] at h
  change _<(k*f.c)^2 at h
  rw [mul_pow] at h
  exact lt_of_mul_lt_mul_left h (sq_nonneg k)

end FourSquareRefinement.Avoid
