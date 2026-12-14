
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

def RemainingSquarefreeBound : Prop :=
  ∀ n : ℕ, 65535<n → Squarefree n → n%8≠7 → n%3≠2 →
    ∃ x y z : ℕ, z  ≤  y ∧ y  ≤  x ∧ n=x^2+y^2+z^2 ∧ 148*(x-z)^2  ≤  81*n

theorem scaling_from_remaining_squarefree (hremain : RemainingSquarefreeBound) :
    OMA.R_oeis_a395008_R1.H2 := by
  have toNarrow {n : ℕ}
      (h : ∃ x y z : ℕ, z  ≤  y ∧ y  ≤  x ∧ n=x^2+y^2+z^2 ∧ 148*(x-z)^2  ≤  81*n) : Narrow n := by
    obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := h
    exact ⟨x,y,z,⟨hzy,hyx,he⟩,hw⟩
  have hsf (n : ℕ) (hn : 1258<n) (hs : Squarefree n) (h8 : n%8≠7) : Narrow n := by
    have h4 : ¬4 ∣ n := by
      intro hd
      have hu := hs 2 hd
      norm_num at hu
    by_cases hsmall : n ≤ 65535
    · obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := FiniteSpread.narrow_to_65535 hn hsmall
        (by simpa only [Nat.dvd_iff_mod_eq_zero] using h4) h8
      exact ⟨x,y,z,⟨hzy,hyx,he.symm⟩,hw⟩
    by_cases h3 : n%3=2
    · obtain ⟨u,v,w,he⟩ := QuaternionBalance.ThreeSquares.primitive h4 h8
      obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := ModThreeSpread.balanced_squarefree_mod_three
        (by omega : 5<n) hs h3 ⟨u,v,w,he.symm⟩
      exact ⟨x,y,z,⟨hzy,hyx,he.symm⟩,by omega⟩
    · exact toNarrow (hremain n (by omega) hs h8 h3)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
  have classif (n : ℕ) (hn : 0<n) (h4 : ¬4 ∣ n) (h8 : n%8≠7) :
      n ∈ exceptions ∨ Narrow n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 1258
      · by_cases h : n ∈ exceptions
        · exact Or.inl h
        · exact Or.inr (small_narrow hn small h4 h8 h)
      apply Or.inr
      by_cases sf : Squarefree n
      · exact hsf n (by omega) sf h8
      rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p,hp,m,he⟩ := sf
      have hn' : n=m*p^2 := by simpa [pow_two,mul_comm] using he
      have mp : 0 < m := by
        by_contra! hm
        simp [show m=0 by omega] at hn'
        omega
      have h2 : p≠2 := by
        rintro rfl
        rw [hn'] at h4
        exact h4 (dvd_mul_left 4 m)
      have hm4 : ¬4 ∣ m := fun hd => h4 (hn' ▸ dvd_mul_of_dvd_left hd _)
      have hmod := (odd_prime_square_mod_eight hp h2).mul_left m
      have hm8 : m%8≠7 := by
        rw [hn'] at h8
        rw [mul_one] at hmod
        have heq : (m*p^2)%8=m%8 := hmod
        omega
      have hm_lt : m<n := by
        rw [hn']
        exact lt_mul_of_one_lt_right mp (one_lt_pow₀ hp.one_lt (by decide))
      rcases ih m hm_lt mp hm4 hm8 with hexc | hnarrow
      · have hexc' : m ∈ QuaternionBalance.smallCores := by
          simpa only [exceptions,QuaternionBalance.smallCores] using hexc
        exact hn' ▸ toNarrow (QuaternionBalance.exceptional_core_prime_lift m hexc' p hp h2 (by omega))
      · exact hn' ▸ narrow_mul_square hnarrow p
  apply bound_from_nonmultiples
  intro n hg h4 hr
  have h8 := record_mod_eight (by omega) hr
  rcases classif n (by omega) h4 h8 with h | h
  · exact exception_not_record hg h hr
  · exact not_record_of_narrow hg h hr

theorem main_from_remaining_squarefree (hremain : RemainingSquarefreeBound) :
    (List.range 12).map (fun i => a (i+1)) = [1,4,10,16,37,58,64,130,148,232,256,445] ∧
      ∀ n : ℕ, 13  ≤  n → a n=4*a (n-5) := by
  apply OMA.R_oeis_a395008_R1.main
  · exact initial_record_set
  · exact scaling_from_remaining_squarefree hremain

end ThreeSquareSpread
