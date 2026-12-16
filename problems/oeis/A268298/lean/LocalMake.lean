import LocalSum
open Finset OMA.S_oeis_a268298
namespace A268298

lemma LocalWing.enlarge {g h L B D x y : ℝ} (w : LocalWing g h L D x y) (hD : D ≤ B) :
    LocalWing g h L B x y := by
  refine ⟨w.pos,w.lt,w.near,w.room,w.err,?_⟩
  exact w.gap.imp (fun hh => hh.trans hD)
    (fun hh => hh.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _)))

lemma local_ordered {R g h x y n c z r s : ℕ} {L D : ℝ}
    (he : 3*n=g*h*x*y) (hz : z ∣ g*h) (hp : 0 < g*h) (hc : c=z*r*s)
    (hl : r ≤ s) (hx : r ∣ x) (hy : s ∣ y) (hd : 0<c) (hu : c ≤ R^24)
    (hn : c ≠ g*y) (hgy : g*y ≤ R^24)
    (hw : |(c:ℝ)-g*y| * D ≤ 14*L*(R:ℝ)^36) (hD : (g:ℝ)*R^12 ≤ D)
    (ha : localBox g h L D x y) :
    localGroup R L g h n := by
  have hz0 := Nat.pos_of_dvd_of_pos hz hp
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero,zero_mul] at hc;omega)
  have hs := hr.trans_le hl
  have hs' : s ≤ R^24 := (Nat.le_mul_of_pos_left s (Nat.mul_pos hz0 hr)).trans (hc ▸ hu)
  have hsq : r ≤ R^12 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul,sq]
    have h := Nat.le_mul_of_pos_left r hz0
    exact (Nat.mul_le_mul h hl).trans (hc ▸ hu)
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := hy
  let l := z*r-g*u+(g*u-z*r)
  have hh : z*r+l=g*u ∨ z*r=g*u+l := by unfold l;omega
  have h1 : 1 ≤ l := by
    have hh' : z*r≠g*u := fun h => hn (by rw [hc,h];ring)
    unfold l;omega
  have h2 : l ≤ R^24 := by
    have hh1 := (Nat.le_mul_of_pos_right (z*r) hs).trans (hc ▸ hu : z*r*s ≤ R^24)
    have hh2 : g*u ≤ R^24 := by
      rw [mul_left_comm] at hgy
      exact (Nat.le_mul_of_pos_left _ hs).trans hgy
    unfold l;omega
  have h3 : |(c:ℝ)-g*(↑(s*u):ℝ)| = (l:ℝ)*s := by
    rw [hc]
    push_cast
    rcases hh with h|h
    · have hh' : (z:ℝ)*r+l=g*u := by exact_mod_cast h
      rw [mul_left_comm (g:ℝ),← hh',show (z:ℝ)*r*s-s*(z*r+l)=-(l*s:ℝ) by ring,
        abs_neg,abs_of_nonneg (by positivity)]
    have hh' : (z:ℝ)*r=g*u+l := by exact_mod_cast h
    rw [hh',show ((g:ℝ)*u+l)*s-g*(s*u)=(l:ℝ)*s by ring,abs_of_nonneg (by positivity)]
  rw [h3] at hw
  have h4 : D ≤ 14*L*(R:ℝ)^36/((l:ℝ)*s) := (le_div_iff₀ (by positivity : 0 < (l:ℝ)*s)).mpr (by rw [mul_comm];exact hw)
  refine ⟨z,Nat.mem_divisors.mpr ⟨hz,hp.ne'⟩,r,mem_Icc.mpr ⟨hr,hl.trans hs'⟩,
    s,mem_Icc.mpr ⟨hs,hs'⟩,l,mem_Icc.mpr ⟨h1,h2⟩,u,hh,?_,t,he,?_⟩
  · exact le_trans (by exact_mod_cast Nat.mul_le_mul_left g hsq) (hD.trans h4)
  push_cast at ha
  exact ha.imp (fun h => h.enlarge h4) (fun h => h.enlarge h4)

lemma local_from {R g h x y n c : ℕ} {L D : ℝ}
    (he : 3*n=g*h*x*y) (hp : 0 < g*h) (hc : c ∣ 3*n)
    (hd : 0<c) (hu : c ≤ R^24) (h1 : c≠g*x) (h2 : c≠g*y)
    (hx : g*x ≤ R^24) (hy : g*y ≤ R^24)
    (hw : |(c:ℝ)-g*x| * D ≤ 14*L*(R:ℝ)^36) (hw' : |(c:ℝ)-g*y| * D ≤ 14*L*(R:ℝ)^36)
    (hD : (g:ℝ)*R^12 ≤ D) (ha : LocalWing g h L D x y) : localGroup R L g h n := by
  rw [he] at hc
  obtain ⟨v,s,hv,hs,he'⟩ := Nat.dvd_mul.mp hc
  obtain ⟨z,r,hz,hr,hz'⟩ := Nat.dvd_mul.mp hv
  rw [← hz'] at he'
  rcases le_total r s with h|h
  · exact local_ordered he hz hp he'.symm h hr hs hd hu h2 hy hw' hD (.inl ha)
  rw [mul_right_comm] at he
  exact local_ordered he hz hp (by rw [← he'];ring) h hs hr hd hu h1 hx hw hD (.inr ha)
