import Local
namespace A401895.Local

/-- The numerator and denominator chosen from the two neighbors of T
produce genuine integer factors, with the prescribed trailing residues. -/
theorem local_factors {T q : ℕ} (tp : 1 < T) (ev : Even T)
    (base : (2331:ℤ) ∣ (T:ℤ)-1) (low : q ∣ T) (p : ℕ) :
    ∃ h : ℕ, Odd h ∧ 0 < h ∧ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧
      3*x*y+2=2*((T:ℤ)^h)^2 ∧
      (T+1:ℤ)^(2*p)*x = 777*(T-1:ℤ)^(2*p)*((T:ℤ)^h+1) ∧
      x ≡ 777 [ZMOD (q:ℤ)] ∧ 2331*y ≡ -2 [ZMOD (q:ℤ)] := by
  obtain ⟨h,odd,minus,plus⟩ := odd_lift tp.le ev (2*p)
  have hp : 0 < h := by obtain ⟨d,hd⟩ := odd;omega
  let Q := (T:ℤ)^h
  let a := 777*(T-1:ℤ)^(2*p)
  let b := (T+1:ℤ)^(2*p)
  have ax : 3*a ∣ Q-1 := by
    apply Dvd.dvd.trans _ minus
    dsimp only [a];rw [pow_succ]
    obtain ⟨k,hk⟩ := base
    exact ⟨k,by linear_combination ((T:ℤ)-1)^(2*p)*hk⟩
  have by' : b ∣ Q+1 := (pow_dvd_pow _ (Nat.le_succ _)).trans plus
  obtain ⟨v,hv⟩ := ax
  obtain ⟨u,hu⟩ := by'
  let x := a*u
  let y := 2*b*v
  have tpos : 1 < (T:ℤ) := by exact_mod_cast tp
  have qpos : 1 < Q := one_lt_pow₀ tpos hp.ne'
  have ap : 0 < a := by dsimp [a];positivity
  have bp : 0 < b := by dsimp [b];positivity
  have up : 0 < u := pos_of_mul_pos_right (by rw [←hu];omega : 0 < b*u) bp.le
  have vp : 0 < v := pos_of_mul_pos_right (by rw [←hv];omega : 0 < 3*a*v) (by positivity)
  have lo' : (T:ℤ) ≡ 0 [ZMOD (q:ℤ)] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast low)
  have Q0 : Q ≡ 0 [ZMOD (q:ℤ)] := by simpa [Q,zero_pow hp.ne'] using lo'.pow h
  have aa : a ≡ 777 [ZMOD (q:ℤ)] := by
    have e := ((lo'.sub_right 1).pow (2*p)).mul_left 777
    simpa [a,pow_mul] using e
  have bb : b ≡ 1 [ZMOD (q:ℤ)] := by simpa [b] using (lo'.add_right 1).pow (2*p)
  have xeq : b*x=a*(Q+1) := by dsimp only [x];linear_combination -a*hu
  have yeq : 3*a*y=2*b*(Q-1) := by dsimp only [y];linear_combination -2*b*hv
  have pr : 3*x*y+2=2*Q^2 := by
    dsimp only [x,y];linear_combination -2*b*u*hv-2*(Q-1)*hu
  refine ⟨h,odd,hp,x,y,mul_pos ap up,mul_pos (by positivity) vp,pr,xeq,?_,?_⟩
  · calc
      x ≡ b*x [ZMOD (q:ℤ)] := by simpa using (bb.mul_right x).symm
      _ = a*(Q+1) := xeq
      _ ≡ 777 [ZMOD (q:ℤ)] := by simpa using aa.mul (Q0.add_right 1)
  · calc
      2331*y ≡ 3*a*y [ZMOD (q:ℤ)] := by simpa using (aa.mul_left 3).symm.mul_right y
      _ = 2*b*(Q-1) := yeq
      _ ≡ -2 [ZMOD (q:ℤ)] := by simpa using (bb.mul_left 2).mul (Q0.sub_right 1)

end A401895.Local
