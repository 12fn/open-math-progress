import TzBox
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tz_box_extract {U p H N g h x y : ℕ} {L : ℝ} (hu : 0<U) (hp : p.Prime)
    (he : U*p=g*y*(h*x)) (e : EntPair N L g h x y) (hm : h*y≤H*p) :
    ∃ z ∈ tzBox U H, fcKey U H N L z p := by
  have hp0 := hp.pos
  have hg := e.gpos
  have hx := e.xpos
  have hy := hx.trans e.xy
  have hhx := (Nat.mul_le_mul_left h e.xy.le).trans hm
  have hgy := e.low.le.trans hhx
  have hgx := (Nat.mul_le_mul_left g e.xy.le).trans hgy
  have h2 (h : p ≤ y) : g ≤ H := (Nat.mul_le_mul_right_iff hp0).mp
    ((Nat.mul_le_mul_left _ h).trans hgy)
  have hd : p ∣ g*y*(h*x) := he ▸ dvd_mul_left _ _
  rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at hd
  rcases hd with (h0|h0)|(h0|h0)
  · have hh : U*p=h*x*y*g := by rw [he];ring
    exact ⟨_,(tz_encode hu hp0 h0 (show U*p=x*y*h*g by rw [he];ring)
      (by rwa [mul_comm]) (by rwa [mul_comm])).1,g,.inl (.inl e),hh⟩
  · have hh : U*p=g*h*x*y := by rw [he];ring
    exact ⟨_,(tz_encode hu hp0 h0 hh hgy hm).2,y,.inr (.inr ⟨e,h2 (Nat.le_of_dvd hy h0)⟩),hh⟩
  · have hh : U*p=g*x*y*h := by rw [he];ring
    exact ⟨_,(tz_encode hu hp0 h0 (show U*p=x*y*g*h by rw [he];ring)
      (by rwa [mul_comm]) (by rwa [mul_comm])).1,h,.inl (.inr e),hh⟩
  have hh : U*p=g*h*y*x := by rw [he];ring
  have hpx := Nat.le_of_dvd hx h0
  have h3 := (Nat.le_mul_of_pos_left y hg).trans (hgy.trans (Nat.mul_le_mul_left H hpx))
  exact ⟨_,(tz_encode hu hp0 h0 hh hgx hhx).2,x,.inr (.inl ⟨e,h2 (hpx.trans e.xy.le),h3⟩),hh⟩
