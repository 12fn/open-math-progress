import ClumpCard
open Finset OMA.S_oeis_a268298
namespace A268298


lemma clump_ordered {R g h x y n c z r s : ℕ} {L : ℝ}
    (he : 3*n=g*h*x*y) (hz : z ∣ g*h) (hp : 0 < g*h) (hc : c=z*r*s)
    (hl : r ≤ s) (hx : r ∣ x) (hy : s ∣ y) (hd : 0<c) (hu : c ≤ R^15)
    (hn : c ≠ g*y) (hw : |(c:ℝ)-g*y| ≤ radius R L)
    (ha : |(g:ℝ)*x-g*y| ≤ (R:ℝ)^11) :
    clump R L g h n := by
  have hz0 := Nat.pos_of_dvd_of_pos hz hp
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero,zero_mul] at hc;omega)
  have hs := hr.trans_le hl
  have hs' : s ≤ R^15 := (Nat.le_mul_of_pos_left s (Nat.mul_pos hz0 hr)).trans (hc ▸ hu)
  have hsq : r^2 ≤ R^15 := by
    rw [sq]
    have h := Nat.le_mul_of_pos_left r hz0
    exact (Nat.mul_le_mul h hl).trans (hc ▸ hu)
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := hy
  refine ⟨z,Nat.mem_divisors.mpr ⟨hz,hp.ne'⟩,r,mem_Icc.mpr ⟨hr,hl.trans hs'⟩,
    s,mem_Icc.mpr ⟨hs,hs'⟩,hsq,t,u,he,?_,?_,?_⟩
  · intro hh
    exact hn (by rw [hc,hh];ring)
  · rw [hc] at hw
    push_cast at hw
    rw [← abs_of_nonneg (Nat.cast_nonneg s : 0 ≤ (s:ℝ)),← abs_mul]
    convert! hw using 2
    ring
  push_cast at ha
  simpa only [mul_assoc] using ha

lemma clump_from {R g h x y n c : ℕ} {L : ℝ}
    (he : 3*n=g*h*x*y) (hp : 0 < g*h) (hc : c ∣ 3*n)
    (hd : 0<c) (hu : c ≤ R^15) (h1 : c≠g*x) (h2 : c≠g*y)
    (hw : |(c:ℝ)-g*x| ≤ radius R L) (hw' : |(c:ℝ)-g*y| ≤ radius R L)
    (ha : |(g:ℝ)*x-g*y| ≤ (R:ℝ)^11) :
    clump R L g h n := by
  rw [he] at hc
  obtain ⟨v,s,hv,hs,he'⟩ := Nat.dvd_mul.mp hc
  obtain ⟨z,r,hz,hr,hz'⟩ := Nat.dvd_mul.mp hv
  rw [← hz'] at he'
  rcases le_total r s with h|h
  · exact clump_ordered he hz hp he'.symm h hr hs hd hu h2 hw' ha
  rw [mul_right_comm] at he
  rw [abs_sub_comm] at ha
  exact clump_ordered he hz hp (by rw [← he'];ring) h hs hr hd hu h1 hw ha

