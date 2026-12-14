import OrSize6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v : Point} {n a b c K : ℤ}

lemma take_line (h : Frame f n K a b c u v) {q r t : ℤ} (hq : 0<q)
    (he : a*r^2+2*b*r+c=q*t) :
    Frame f (q*n) K (a*q) (a*r+b) t (u.comb v q 0) (u.comb v r 1) := by
  refine ⟨combine h.hu h.hv _ _,combine h.hu h.hv _ _,mul_pos hq h.pos,
    by linear_combination h.det-a*he,h.hk,?_,?_,?_⟩
  · rw [norm_comb,h.nu];ring
  · rw [norm_comb,h.nu,h.nv,h.mid]
    linear_combination n*he
  rw [bilinear,h.nu,h.mid]
  ring

lemma root {q : ℕ} (hq : q.Prime) (hs : IsSquare (-(K:ZMod q)))
    (hd : a*c-b^2=K) (ha : ¬(q:ℤ) ∣ a) :
    ∃ r : ℤ, (q:ℤ) ∣ a*r^2+2*b*r+c := by
  have : Fact q.Prime := ⟨hq⟩
  have hn : (a:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  obtain ⟨s,hs⟩ := hs
  let r : ZMod q := (s-b)/a
  have hr : (a:ZMod q)*r+b=s := by
    dsimp [r];rw [mul_div_cancel₀ _ hn];ring
  refine ⟨r.val,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have he : (a:ZMod q)*c-b^2=K := by rw [← hd];push_cast;rfl
  apply mul_left_cancel₀ hn
  rw [← hr] at hs
  linear_combination he-hs

lemma step (h : Frame f n K a b c u v) {q : ℕ} (hq : q.Prime) (hs : IsSquare (-(K:ZMod q))) :
    ∃ a b c u v, Frame f (q*n) K a b c u v := by
  have hp : 0<(q:ℤ) := by exact_mod_cast hq.pos
  by_cases ha : (q:ℤ) ∣ a
  · obtain ⟨t,ht⟩ := ha
    exact ⟨_,_,_,_,_,take_line (r:=0) (t:=t) h.swap hp (by simpa using ht)⟩
  obtain ⟨r,t,ht⟩ := root hq hs h.det ha
  exact ⟨_,_,_,_,_,take_line h hp ht⟩
end FourSquareRefinement.Oriented
