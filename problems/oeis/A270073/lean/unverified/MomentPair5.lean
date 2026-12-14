import MomentSum5
namespace FourSquareRefinement.Moment
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

lemma trivial_corr (hc : Fintype.card F=p^2) (a b c d : F) :
    corr a b c d≤(p:ℝ)^2 := by
  unfold corr
  calc
    _ ≤ ∑ _x : F, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      apply (le_abs_self _).trans
      simp only [abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (abs_le _) (abs_nonneg _) (abs_le _))
        (abs_nonneg _) (abs_le _)) (abs_nonneg _) (abs_le _)
    _ = _ := by simp [hc]

lemma perm1 (a b c d : F) : corr a b c d=corr b a c d := by
  unfold corr;apply sum_congr rfl;intros;ring

lemma perm2 (a b c d : F) : corr a b c d=corr c b a d := by
  unfold corr;apply sum_congr rfl;intros;ring

lemma perm3 (a b c d : F) : corr a b c d=corr d b c a := by
  unfold corr;apply sum_congr rfl;intros;ring

variable [CharP F p]

lemma mixed (hc : Fintype.card F=p^2) (hp : 20≤p) (ho : p%2=1)
    (a : F) (he : c≠d) : corr a a c d≤201*(p:ℝ) := by
  by_cases ha : a=c
  · subst c
    rw [perm3]
    exact single hc hp ho he.symm he.symm he.symm
  rw [perm2]
  exact single hc hp ho (Ne.symm ha) (Ne.symm ha) he

noncomputable def tie (a b : F) : ℝ := if b=a then 1 else 0
omit [Field F] [Fintype F] in
lemma tie_nonneg (a b : F) : 0≤tie a b := by unfold tie;split <;> norm_num

lemma estimate (hc : Fintype.card F=p^2) (hp : 20≤p) (ho : p%2=1)
    (a b c d : F) :
    corr a b c d ≤ 201*(p:ℝ)+
      (p:ℝ)^2*(tie a b*tie c d+tie a c*tie b d+tie a d*tie b c) := by
  have hn (x y z w : F) : 0≤tie x y*tie z w :=
    mul_nonneg (tie_nonneg _ _) (tie_nonneg _ _)
  have ht : corr a b c d≤201*(p:ℝ) ∨
      1≤tie a b*tie c d+tie a c*tie b d+tie a d*tie b c := by
    by_cases hb : a=b
    · subst b
      by_cases he : c=d
      · right;subst d;unfold tie;split_ifs <;> norm_num <;> contradiction
      exact .inl (mixed hc hp ho _ he)
    by_cases he : a=c
    · subst c
      by_cases h : b=d
      · right;subst d;unfold tie;split_ifs <;> norm_num <;> contradiction
      left
      rw [perm1,perm2]
      have hh := mixed hc hp ho a h
      convert hh using 1
    by_cases he' : a=d
    · subst d
      by_cases h : b=c
      · right;subst c;unfold tie;split_ifs <;> norm_num <;> contradiction
      left
      rw [perm1,perm3]
      have hh := mixed hc hp ho a h
      unfold corr at *
      convert hh using 1
      apply sum_congr rfl;intros;ring
    exact .inl (single hc hp ho hb he he')
  rcases ht with hh|hh
  · exact hh.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (add_nonneg
      (add_nonneg (hn _ _ _ _) (hn _ _ _ _)) (hn _ _ _ _))))
  exact (trivial_corr hc _ _ _ _).trans ((le_mul_of_one_le_right (sq_nonneg _) hh).trans
    (le_add_of_nonneg_left (by positivity)))

end FourSquareRefinement.Moment
