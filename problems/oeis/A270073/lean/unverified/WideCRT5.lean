import Wide5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma wide_allowed (hn : v.N%8=7) (hq : v.Q=0) (hx : 0≤v.x*v.y)
    (hc : clean v) (D : ℤ) (hd : 0≤D) :
    ∃ f : Spin, f.Contains v ∧ D*|pivot f|<f.c^2 ∧ allowed (A f) (C f) (pivot f).natAbs := by
  have hx' : 0<v.x*v.y := by have := classify hn hq;omega
  have hz : v.z≠0 := by
    intro he
    apply not_square hn hq
    refine ⟨v.t,?_⟩
    unfold Q at hq
    rw [he] at hq
    linarith
  obtain ⟨f,g,h⟩ := decompose v hq
  have hr := res_pos hq hx'
  obtain ⟨k,hk⟩ := avoid h hc hr
  obtain ⟨u,t,hu,hd',hh⟩ := wide (changeBasis h k) hx' hz _ D hr.ne' hd
  refine ⟨u,⟨t,hu⟩,hd',?_⟩
  intro q hp hdiv ha hb he
  have : Fact q.Prime := ⟨hp⟩
  have hbad : bad q u := ⟨Int.natAbs_dvd_natAbs.mp (by simpa using hdiv),ha,hb⟩
  exact hk q hp he (hh q (res_div he hu hbad) hbad)

lemma clean_of {n : ℕ} (h : v.N=n) (hn : ∀ q : ℕ, q.Prime → q%4=1 → ¬ q ∣ n) :
    clean v := by
  rintro q hp hq ⟨_,_,hd⟩
  rw [h,Int.cast_natCast,ZMod.natCast_eq_zero_iff] at hd
  exact hn q hp hq hd

end FourSquareRefinement.Avoid
