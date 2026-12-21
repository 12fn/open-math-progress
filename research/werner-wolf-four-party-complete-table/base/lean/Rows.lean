import Walsh
import Norms

namespace Bell
noncomputable section

lemma poly22 : poly 22 = form A22 B22 := by
  funext u v w t
  rw [poly,w22]
  norm_num [evaluate, form, tri, A22, B22]
  ring

lemma poly279 : poly 279 = form A279 B22 := by
  funext u v w t
  rw [poly,w279]
  norm_num [evaluate, form, tri, A279, B22]
  ring

lemma poly360 : poly 360 = form A360 B360 := by
  funext u v w t
  rw [poly,w360]
  norm_num [evaluate, form, tri, A360, B360]
  ring

private lemma negInv {t : ℂ} (h : ‖t‖ = 1) : ‖-t⁻¹‖ = 1 := by
  rw [norm_neg,norm_inv,h,inv_one]

set_option maxHeartbeats 500000 in
lemma poly319 (u v w t : ℂ) (hw : ‖w‖ = 1) (ht : ‖t‖ = 1) :
    ‖form A319 B319 u v w t‖ = ‖poly 319 (-t⁻¹) u v (-w⁻¹)‖ := by
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have ht' : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
  have H : form A319 B319 u v w t = w*t*poly 319 (-t⁻¹) u v (-w⁻¹) := by
    rw [poly,w319]
    norm_num [evaluate, form, tri, A319, B319]
    field_simp
    ring
  rw [H,norm_mul,norm_mul,hw,ht,one_mul,one_mul]

lemma relabel {s : ℝ} (h : Optimum (form A319 B319) s) : Optimum (poly 319) s := by
  constructor
  · intro u v w t hu hv hw ht
    have g := h.1 v w (-t⁻¹) (-u⁻¹) hv hw (negInv ht) (negInv hu)
    rw [poly319 _ _ _ _ (negInv ht) (negInv hu)] at g
    simpa using g
  · obtain ⟨u,v,w,t,hu,hv,hw,ht,e⟩ := h.2
    rw [poly319 _ _ _ _ hw ht] at e
    exact ⟨_,_,_,_,negInv ht,hu,hv,negInv hw,e⟩

def Certified (n : ℕ) (I : Set ℝ) (f a b : ℝ → ℝ) :=
  (∃ r ∈ I, f r = 0) ∧ ∀ r ∈ I, f r = 0 → Optimum (poly n) (score a b r)

theorem row22 : Certified 22 I22 f22 a22 b22 := by
  refine ⟨root22, fun r hr e => ?_⟩
  rw [poly22]
  exact optimize normA22 normB22 (peak22 hr e)

theorem row279 : Certified 279 I279 f279 a279 b22 := by
  refine ⟨root279, fun r hr e => ?_⟩
  rw [poly279]
  exact optimize normA279 normB22 (peak279 hr e)

theorem row319 : Certified 319 I319 f319 a319 b319 :=
  ⟨root319, fun _ hr e => relabel (optimize normA319 normB319 (peak319 hr e))⟩

theorem row360 : Certified 360 I360 f360 a360 b360 := by
  refine ⟨root360, fun r hr e => ?_⟩
  rw [poly360]
  exact optimize normA360 normB360 (peak360 hr e)

#print axioms row22
#print axioms row279
#print axioms row319
#print axioms row360
end
end Bell
