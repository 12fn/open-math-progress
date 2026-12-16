import OrGauss6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v : Point} {n a b c K : ℤ}

def Cap (K a r : ℤ) := a≤r ∧ r≤K ∧ a*r≤2*K

lemma max_bound (ha : 0<a) (hd : a*c-b^2=K) (hb : 0≤b)
    (hr : 2*b≤a) (hc : a≤c) : Cap K a c ∧
      (0<b → Cap K a (a+c-2*b)) := by
  have e : a*(a+c-2*b)≤2*K := by
    nlinarith only [hd,mul_nonneg ha.le (sub_nonneg.mpr hc),
      mul_nonneg hb (show 0≤a-b by omega)]
  have e' : 0<b → a+c-2*b≤K := by
    intro h
    have h₁ := mul_le_mul (show b-1≤a-1 by omega) (show b-1≤c-1 by omega)
      (by omega : 0≤b-1) (by omega : 0≤a-1)
    nlinarith only [hd,h₁]
  refine ⟨⟨hc,?_,?_⟩,fun h => ⟨by omega,e' h,e⟩⟩
  · rcases eq_or_lt_of_le hb with h|h
    · subst b;nlinarith
    have := e' h
    omega
  · nlinarith only [e,mul_nonneg ha.le (sub_nonneg.mpr hr)]

lemma reduced_hit (h : Frame f n K a b c u v) (hb : 0≤b) (hr : 2*b≤a) (hc : a≤c) :
    ∃ (r : ℤ) (w : Point), f.Contains w ∧ w.N=n*r ∧ 0≤w.x*w.y ∧ Cap K a r := by
  have hp := h.first
  obtain ⟨he,ht⟩ := max_bound hp h.det hb hr hc
  have h₁ : u.dot v<u.N := by
    rw [h.mid,h.nu]; exact mul_lt_mul_of_pos_left (by omega) h.pos
  have h₂ : u.dot v<v.N := by
    rw [h.mid,h.nv]; exact mul_lt_mul_of_pos_left (by omega) h.pos
  have h₃ : 0≤u.dot v := by rw [h.mid]; exact mul_nonneg h.pos.le hb
  rcases orient h.hu h.hv h₃ h₁ h₂ with hu|hv|⟨ho,hv⟩
  · exact ⟨a,u,h.hu,h.nu,hu,le_rfl,hc.trans he.2.1,
      (mul_le_mul_of_nonneg_left hc hp.le).trans he.2.2⟩
  · exact ⟨c,v,h.hv,h.nv,hv,he⟩
  rw [h.mid] at ho
  refine ⟨_,_,combine h.hv h.hu _ _,?_,hv,ht (pos_of_mul_pos_right ho h.pos.le)⟩
  rw [norm_comb,symmDot v u,h.mid,h.nu,h.nv]
  ring
end FourSquareRefinement.Oriented
