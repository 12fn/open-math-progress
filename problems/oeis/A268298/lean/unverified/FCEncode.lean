import FCBox
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_box_extract {U p C N g h x y : ℕ} {L : ℝ} (hu : 0<U) (hp : p.Prime) (hc : U ≤ C*p)
    (he : U*p=g*y*(h*x)) (e : EntPair N L g h x y) :
    ∃ z ∈ fcBox U C, fcKey U C N L z p := by
  have hp0 := hp.pos
  have hC : 0 < C := Nat.pos_of_mul_pos_right (hu.trans_le hc)
  have hg := e.gpos
  have hx := e.xpos
  have hy := hx.trans e.xy
  have h1 : g*y ≤ C*p := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [sq,sq]
    exact (Nat.mul_le_mul_left _ e.low.le).trans (he ▸
      Nat.mul_le_mul hc (Nat.le_mul_of_pos_left p hC) : g*y*(h*x) ≤ C*p*(C*p))
  have h2 (h : p ≤ y) : g ≤ C := (Nat.mul_le_mul_right_iff hp0).mp
    ((Nat.mul_le_mul_left _ h).trans h1)
  have hgy : g*y ≤ 18*C*p := h1.trans (by nlinarith)
  have hhx : h*x ≤ 18*C*p := e.high.le.trans (by nlinarith)
  have hd : p ∣ g*y*(h*x) := he ▸ dvd_mul_left _ _
  rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at hd
  rcases hd with (h0|h0)|(h0|h0)
  · have hh : U*p=h*x*y*g := by rw [he];ring
    exact ⟨_,(fc_encode hu hp0 h0 hh (by rw [mul_comm];exact hgy)).1,g,.inl (.inl e),hh⟩
  · have hh : U*p=g*h*x*y := by rw [he];ring
    exact ⟨_,(fc_encode hu hp0 h0 (show U*p=h*x*g*y by rw [he];ring) hgy).2.1,y,.inr (.inr ⟨e,h2 (Nat.le_of_dvd hy h0)⟩),hh⟩
  · have hh : U*p=g*x*y*h := by rw [he];ring
    exact ⟨_,(fc_encode hu hp0 h0 (show U*p=g*y*x*h by rw [he];ring) (by rw [mul_comm];exact hhx)).2.2,h,.inl (.inr e),hh⟩
  have hh : U*p=g*h*y*x := by rw [he];ring
  have hpx := Nat.le_of_dvd hx h0
  have h3 := (Nat.le_mul_of_pos_left y hg).trans (h1.trans (Nat.mul_le_mul_left C hpx))
  exact ⟨_,(fc_encode hu hp0 h0 (show U*p=g*y*h*x by rw [he];ring) hhx).2.2,x,.inr (.inl ⟨e,h2 (hpx.trans e.xy.le),h3⟩),hh⟩
lemma fc_box_close {p U i j C : ℕ} (hp : p.Prime) (hu : 0<U) (hc : U ≤ C*p)
    (hm : magClose (U*p) i j) :
    ∃ z ∈ fcBox U C, fcKey U C (18*U^2) (fcLog U) z p := by
  have hp0 := hp.pos
  have h := fc_upper hp hm
  have hh : U*p ≤ 18*U^2 := by nlinarith
  have hL : 4*Real.log (2*↑(U*p):ℝ) ≤ fcLog U := by
    have h1 : (2:ℝ)*↑(U*p) ≤ 36*U^2 := by exact_mod_cast (by omega : 2*(U*p) ≤ 36*U^2)
    have h2 := Real.log_le_log (by positivity) h1
    unfold fcLog;linarith
  obtain ⟨g,k,x,y,he,e⟩ := ent_from_close (by positivity) hh hL hm
  exact fc_box_extract hu hp hc he e
