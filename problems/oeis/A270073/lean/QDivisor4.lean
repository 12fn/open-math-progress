import QExist4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma common (hq : q.Prime) (h₇ : q%8=7) (s : Sample q x y)
    (hl : l.Prime) (hx : (l:ℤ) ∣ x) (hy : (l:ℤ) ∣ y) : False := by
  obtain ⟨a,b,he⟩ := s.witness
  have hd : (l:ℤ) ∣ a*x+b*y := dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  have hh : (l:ℤ) ∣ (q:ℤ) := (Int.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp
    (by rw [← he];exact pow_dvd_pow_of_dvd hd 2)
  have : l=q := (Nat.prime_dvd_prime_iff_eq hl hq).mp (Int.natCast_dvd_natCast.mp hh)
  subst l
  obtain ⟨c,rfl⟩ := hx
  obtain ⟨d,rfl⟩ := hy
  have hz : (q:ℤ)^4 ∣ form ((q:ℤ)*c) ((q:ℤ)*d) :=
    ⟨form c d,by unfold form;ring⟩
  have h := (Int.le_of_dvd s.pos hz).trans_lt s.lim
  have ha : (7:ℤ)≤q := by omega
  have hb : 7≤(q:ℤ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (q:ℤ))]

lemma roots [Fact l.Prime] (ht : (2:ZMod l)≠0) {X Y : ZMod l} (hy : Y≠0)
    (he : X^4+2*X^2*Y^2+4*Y^4=0) : IsSquare (-3:ZMod l) ∧ IsSquare (2:ZMod l) := by
  let u := X^2/(2*Y^2)
  have h : u^2+u+1=0 := by
    unfold u
    field_simp
    linear_combination he
  have hu : u^3=1 := by linear_combination (u-1)*h
  refine ⟨⟨2*u+1,?_⟩,⟨X*u/Y,?_⟩⟩
  · linear_combination -4*h
  have hv : u*(2*Y^2)=X^2 := div_mul_cancel₀ _ (mul_ne_zero ht (pow_ne_zero 2 hy))
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hy hy)]
  linear_combination u^2*hv - 2*Y^2*hu


end FourSquareRefinement.QuarticEdge
