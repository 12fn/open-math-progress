import OrThree6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v : Point} {n a b c K : ℤ}

structure Frame (f : Spin) (n K a b c : ℤ) (u v : Point) : Prop where
  hu : f.Contains u
  hv : f.Contains v
  pos : 0<n
  det : a*c-b^2=K
  hk : 0<K
  nu : u.N=n*a
  nv : v.N=n*c
  mid : u.dot v=n*b

namespace Frame
variable (h : Frame f n K a b c u v)
include h

lemma first : 0<a := by
  have he : 0<a*c := by nlinarith [h.det,h.hk,sq_nonneg b]
  have hc := nonneg_of_mul_nonneg_right (h.nv ▸ Collision.norm_nonneg v : 0≤n*c) h.pos
  exact pos_of_mul_pos_left he hc

lemma change (k : ℤ) : Frame f n K (c-2*b*k+a*k^2) (b-a*k) a (v.comb u 1 (-k)) u := by
  refine ⟨combine h.hv h.hu _ _,h.hu,h.pos,by linear_combination h.det,h.hk,?_,h.nu,?_⟩
  · rw [norm_comb,symmDot v u,h.mid,h.nu,h.nv]
    ring
  · have : (v.comb u 1 (-k)).dot u=u.dot v-k*u.N := by
      simp only [comb,Point.dot,N];ring
    rw [this,h.mid,h.nu];ring

lemma swap : Frame f n K c b a v u :=
  ⟨h.hv,h.hu,h.pos,by rw [mul_comm,h.det],h.hk,h.nv,h.nu,by rw [symmDot,h.mid]⟩

lemma flip : Frame f n K a (-b) c u (v.comb v (-1) 0) := by
  refine ⟨h.hu,combine h.hv h.hv _ _,h.pos,by rw [neg_sq,h.det],h.hk,h.nu,?_,?_⟩
  · rw [norm_comb,h.nv];ring
  simp only [Point.dot,comb]
  have := h.mid
  unfold Point.dot at this
  linear_combination -this

omit h in
lemma reduce {a b c : ℤ} {u v : Point} (h : Frame f n K a b c u v) : ∃ (a b c : ℤ) (u v : Point), Frame f n K a b c u v ∧ 0≤b ∧ 2*b≤a ∧ a≤c := by
  obtain ⟨k,hl,hr⟩ := center a b h.first
  have h' := h.change k
  rcases lt_or_ge (c-2*b*k+a*k^2) a with ht|ht
  · exact reduce h'
  rcases le_total 0 (b-a*k) with hp|hp
  · exact ⟨_,_,_,_,_,h'.swap,hp,hr,ht⟩
  exact ⟨_,_,_,_,_,h'.swap.flip,by omega,by omega,ht⟩
termination_by a.toNat
decreasing_by
  have := h.first
  omega
end Frame
end FourSquareRefinement.Oriented
