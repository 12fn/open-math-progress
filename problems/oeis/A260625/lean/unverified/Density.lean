
theorem squarefree_progression {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧ Good k ∧
      ∃ x y w a : ℕ, 0 < x ∧ 0 < y ∧ k = x^2+y^2+y^2+w^2 ∧ x*y*y = (x+16*y)*a^2 := by
  let M := 24*m
  have hM : 0 < M := by unfold M; positivity
  have h6 : 6 ∣ M := (by decide : 6 ∣ 24).trans (dvd_mul_right _ m)
  have h8 : 8 ∣ M^2 := ((by decide : 8 ∣ 24).trans (dvd_mul_right _ m)).trans
    (dvd_pow_self M (by decide : 2 ≠ 0))
  have hm' : m ∣ M^2 := (dvd_mul_left _ _).trans (dvd_pow_self M (by decide : 2 ≠ 0))
  obtain ⟨x,y,w,hx,hy,_,he,a,ha⟩ :=
    integral_ratio_congruence h7 (M^2) (by positivity)
  let D := x^2+y^2+y^2
  have hd : 0 < D := by unfold D; positivity
  have hw : n ≡ w^2+D [MOD M^2] := by rw [add_comm]; exact he
  obtain ⟨W,hW,hW',hsf⟩ := squarefree_shift hs hM h6 hd hw N
  have e := ((hW'.pow 2).add_right D).trans hw.symm
  have e' : W^2+D = x^2+y^2+y^2+W^2 := add_comm _ _
  refine ⟨W^2+D, by nlinarith, hsf, (show (W^2+D)%8 = n%8 from e.of_dvd h8).trans h7,
    e.of_dvd hm', ⟨x,y,y,W,hx,le_rfl,e',(x+3*y+13*y)*a,?_⟩,
    x,y,W,a,hx,hy,e',?_⟩
  · linear_combination (x+3*y+13*y)*ha
  · linear_combination ha

theorem large_squarefree_solutions (K N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ NeedsLarge K k ∧ Good k := by
  let m := 8 * K.factorial
  have hm : 0 < m := by unfold m; positivity
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p,_,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_one.neg :
    IsUnit (-1 : ZMod m)) N
  have hp1 : m ∣ p+1 := by rw [← ZMod.natCast_eq_zero_iff]; simp [he]
  have h7 := (progression hp1).1
  obtain ⟨k,hk,hks,hk7,hmod,hg,-⟩ :=
    squarefree_progression hp.squarefree h7 hm N
  exact ⟨k,hk,hks,hk7,(progression (((hmod.add_right 1).dvd_iff (dvd_refl m)).mpr hp1)).2,hg⟩

end FourSquares13
#print axioms FourSquares13.squarefree_progression
#print axioms FourSquares13.large_squarefree_solutions
