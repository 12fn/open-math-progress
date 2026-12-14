import EdgeBound
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem even_size (h : Word c l) : 2 ∣ distance l := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    rw [distance_cons]
    exact dvd_add h.step_even (ih h.next)

theorem twice_odd (hx : ¬2 ∣ x) (hd : x ∣ d) (he : 2 ∣ d) : 2*x ∣ d :=
  ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hx).mul_dvd_of_dvd_of_dvd he hd

theorem gap_exact (h : Word c (R::(u++R::l))) (hl : u.length ≤ 3)
    (hs : ∀ z ∈ u, z ≤ R) : distance u = R+1 := by
  have hv := (show Word c ((R::u)++R::l) from h).split.1
  have hm := twice_odd h.first_odd h.between hv.even_size
  have hd := hv.positive (by simp)
  have hu := (distance_size hs).trans (Nat.mul_le_mul_right _ hl)
  have h1 := Nat.le_of_dvd hd hm
  have h2 := Nat.dvd_sub hm (dvd_refl _)
  rw [distance_cons] at h1 h2
  have hr := h.first
  by_contra! hh
  have := Nat.le_of_dvd (show 0<R-1+distance u-2*R by omega) h2
  omega

theorem gap_shift (h : Word c (R::(u++R::l))) (hd : 1≤distance u) :
    R ∣ distance u-1 := by
  have hh := Nat.dvd_sub h.between (dvd_refl _)
  have := h.first
  rwa [distance_cons,show R-1+distance u-R=distance u-1 by omega] at hh


theorem crossed_impossible (h : Word c (R::x::y::R::y::x::R::l))
    (he : R+3=x+y) : False := by
  have hh := h.next
  have hk := hh.next
  have hxo := hh.first_odd
  have hyo := hk.first_odd
  have hx := hh.first
  have hy := hk.first
  have hd := hk.congruent_two (dvd_refl _) (dvd_refl _)
  have h5 : x ≠ 5 := by
    intro h5
    have hp := (Trio.incoming hh).2.2.1
    rw [h5] at hp
    exact absurd hp (by decide)
  have hl : 5 < x := by
    by_contra! hu
    have ht := Nat.dvd_sub (dvd_refl _) hd
    have := Nat.le_of_dvd (show 0<y-(R-2) by omega) ht
    omega
  have h₁ := Nat.dvd_sub hd (dvd_refl _)
  rw [show R-2-y=x-5 by omega] at h₁
  have h₁' := Nat.le_of_dvd (show 0<x-5 by omega) (twice_odd hyo h₁ (by omega))
  have hu : Word (c+10*(R-1)) (x::([y,R,y]++x::R::l)) := hh
  have h₂ := hu.gap_shift (by simp [distance];omega)
  simp only [distance_cons,distance_nil] at h₂
  have h₃ := Nat.dvd_sub h₂ (dvd_refl _)
  rw [show (y-1+(R-1+(y-1+0))-1)-x=3*y-7 by omega] at h₃
  have := Nat.le_of_dvd (show 0<3*y-7 by omega) (twice_odd hxo h₃ (by omega))
  omega

end ZeroSpacing.Word

