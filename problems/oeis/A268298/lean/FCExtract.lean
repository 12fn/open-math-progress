import FCKey
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_triple {U p a b c j : ℕ} (hu : 0<U) (hp : 0<p) (hd : p ∣ j)
    (he : U*p=a*b*c*j) :
    (a,b,c) ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors := by
  have hh : a*b*c ∣ U := by
    obtain ⟨l,rfl⟩ := hd
    exact ⟨l,Nat.eq_of_mul_eq_mul_right hp (by rw [he];ring)⟩
  have h1 := (dvd_mul_right (a*b) c).trans hh
  simp only [mem_product,Nat.mem_divisors]
  exact ⟨⟨(dvd_mul_right a b).trans h1,hu.ne'⟩,
    ⟨(dvd_mul_left b a).trans h1,hu.ne'⟩,⟨(dvd_mul_left c _).trans hh,hu.ne'⟩⟩

lemma fc_extract {U p C N g h x y : ℕ} {L : ℝ} (hu : 0<U) (hp : p.Prime) (hc : U ≤ C*p)
    (he : U*p=g*y*(h*x)) (e : EntPair N L g h x y) :
    ∃ z ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors, fcKey U C N L z p := by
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
  have hd : p ∣ g*y*(h*x) := he ▸ dvd_mul_left _ _
  rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at hd
  rcases hd with (h0|h0)|(h0|h0)
  · have hh : U*p=h*x*y*g := by rw [he];ring
    exact ⟨_,fc_triple hu hp0 h0 hh,g,.inl (.inl e),hh⟩
  · have hh : U*p=g*h*x*y := by rw [he];ring
    exact ⟨_,fc_triple hu hp0 h0 hh,y,.inr (.inr ⟨e,h2 (Nat.le_of_dvd hy h0)⟩),hh⟩
  · have hh : U*p=g*x*y*h := by rw [he];ring
    exact ⟨_,fc_triple hu hp0 h0 hh,h,.inl (.inr e),hh⟩
  have hh : U*p=g*h*y*x := by rw [he];ring
  have hpx := Nat.le_of_dvd hx h0
  have h3 := (Nat.le_mul_of_pos_left y hg).trans (h1.trans (Nat.mul_le_mul_left C hpx))
  exact ⟨_,fc_triple hu hp0 h0 hh,x,.inr (.inl ⟨e,h2 (hpx.trans e.xy.le),h3⟩),hh⟩
