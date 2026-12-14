import ClumpMake
open Finset OMA.S_oeis_a268298
namespace A268298


lemma small_ratio_reduce {R g h : ℕ} {L : ℝ} (hg : 0<g) (hh : g<h)
    (hs : g ≤ R^2) (ht : Tight R L ((h:ℝ)/g)) :
    ∃ i j m : ℕ, SmallRatio R L i j ∧ g=i*m ∧ h=j*m := by
  let m := g.gcd h
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ hg
  have hi : g/m*m=g := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hj : h/m*m=h := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hi0 : 0 < g/m := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hi;omega)
  have hij : g/m < h/m := (Nat.mul_lt_mul_right hm).mp (by rw [hi,hj];exact hh)
  refine ⟨g/m,h/m,m,⟨hi0,hij,(Nat.div_le_self _ _).trans hs,
    Nat.coprime_div_gcd_div_gcd hm,?_⟩,hi.symm,hj.symm⟩
  have h1 : ((g/m:ℕ):ℝ)*m=g := by exact_mod_cast hi
  have h2 : ((h/m:ℕ):ℝ)*m=h := by exact_mod_cast hj
  rwa [← h1,← h2,mul_div_mul_right _ _ (by positivity : (m:ℝ)≠0)] at ht

lemma clustered_from {R g h x y n c : ℕ} {L : ℝ} (he : 3*n=g*y*(h*x))
    (hg : 0<g) (hh : g<h) (hs : g ≤ R^2) (ht : Tight R L ((h:ℝ)/g))
    (hc : c ∣ 3*n) (hd : 0<c) (hu : c ≤ R^15) (h1 : c≠g*x) (h2 : c≠g*y)
    (hw : |(c:ℝ)-↑(g*x)| ≤ radius R L) (hw' : |(c:ℝ)-↑(g*y)| ≤ radius R L)
    (ha : |(↑(g*x):ℝ)-↑(g*y)| ≤ (R:ℝ)^11) :
    clustered R L n := by
  obtain ⟨i,j,m,hi,hg',hh'⟩ := small_ratio_reduce hg hh hs ht
  subst g h
  have he' : 3*n=i*j*(m*x)*(m*y) := by rw [he];ring
  have hi0 := hi.pos
  have hj := hi0.trans hi.low
  rw [mul_assoc] at h1 h2
  push_cast at hw hw' ha
  simp only [mul_assoc] at hw hw' ha
  exact ⟨i,j,hi,clump_from he' (by positivity) hc hd hu h1 h2
    (by push_cast;exact hw) (by push_cast;exact hw') (by push_cast;exact ha)⟩

