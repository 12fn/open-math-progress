import LocalMake
open Finset OMA.S_oeis_a268298
namespace A268298

lemma LocalWing.scale {g h L B x y m : ℝ} (hm : 0 < m) (w : LocalWing (g*m) (h*m) L B x y) :
    LocalWing g h L B (m*x) (m*y) := by
  refine ⟨mul_pos hm w.pos,mul_lt_mul_of_pos_left w.lt hm,?_,?_,?_,?_⟩
  · rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left w.near hm.le
  · simpa only [mul_assoc] using w.room
  · simpa only [entDiff,mul_assoc] using w.err
  rw [← mul_sub]
  rcases w.gap with h|h
  · exact .inl (by rwa [← mul_assoc])
  right
  rw [mul_pow,mul_pow,mul_left_comm B]
  gcongr

lemma local_reduce {R g h x y n c : ℕ} {L D : ℝ} (he : 3*n=g*y*(h*x))
    (hg : 0<g) (hh : g<h) (hs : g ≤ (R^2)^2) (ht : Tight (R^2) L ((h:ℝ)/g))
    (hc : c ∣ 3*n) (hd : 0<c) (hu : c ≤ R^24) (h1 : c≠g*x) (h2 : c≠g*y)
    (hx : g*x ≤ R^24) (hy : g*y ≤ R^24)
    (hw : |(c:ℝ)-↑(g*x)| * D ≤ 14*L*(R:ℝ)^36) (hw' : |(c:ℝ)-↑(g*y)| * D ≤ 14*L*(R:ℝ)^36)
    (hD : (g:ℝ)*R^12 ≤ D) (ha : LocalWing g h L D x y) : localCluster R L n := by
  obtain ⟨i,j,m,hi,hg',hh'⟩ := small_ratio_reduce hg hh hs ht
  subst g h
  have he' : 3*n=i*j*(m*x)*(m*y) := by rw [he];ring
  have hi0 := hi.pos
  have hj := hi0.trans hi.low
  have hm : 0 < m := Nat.pos_of_mul_pos_left hg
  rw [mul_assoc] at h1 h2 hx hy
  push_cast at hw hw' ha
  simp only [mul_assoc (i:ℝ)] at hw hw'
  have hD' : (i:ℝ)*R^12 ≤ D := by
    apply le_trans _ hD
    gcongr
    exact Nat.le_mul_of_pos_right i hm
  refine ⟨i,j,hi,local_from he' (by positivity) hc hd hu h1 h2 hx hy
    (by push_cast;exact hw) (by push_cast;exact hw') hD' ?_⟩
  push_cast
  exact ha.scale (by positivity)
