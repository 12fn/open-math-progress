import PlusLocal

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem rated_bad_one (hp : p.Prime) (ho : p%4=3) (hm : p∣8*n+1) :
    rated n (p^1) = if adjust n p then -2 else -1 := by
  rw [rated_apply,wt_apply hp (by decide : 0<1),pow_one,pow_one,roots_bad hp (by omega) hm,card_singleton,
    Nat.cast_one,mul_one,cutCoeff,if_pos rfl,sign_res,if_neg (by omega : p%4≠1),if_pos ho]

theorem rated_bad_two (hp : p.Prime) (ho : p%4=3) (hm : p∣8*n+1) :
    rated n (p^2) = if adjust n p then (p:ℝ) else 0 := by
  rw [rated_apply,wt_apply hp (by decide : 0<2)]
  split
  next h =>
    rw [roots_square hp (by omega) h.2]
    norm_num [cutCoeff]
  next h =>
    have ht : ¬p^2∣8*n+1 := fun h' => h ⟨ho,h'⟩
    rw [roots_once hp (by omega) hm ht 0,card_empty,Nat.cast_zero,mul_zero]

theorem rated_bad_last (hp : p.Prime) (ho : p%4=3) (hm : p∣8*n+1) (j : ℕ) :
    rated n (p^(j+3))=0 := by
  rw [rated_apply,wt_apply hp (by omega : 0<j+3)]
  split
  · rw [cutCoeff,if_neg (by omega),if_neg (by omega),zero_mul]
  next h =>
    have ht : ¬p^2∣8*n+1 := fun h' => h ⟨ho,h'⟩
    rw [roots_once hp (by omega) hm ht (j+1),card_empty,Nat.cast_zero,mul_zero]

theorem bad_plus (hp : p.Prime) (ho : p%4=3) (hm : p∣8*n+1) (k : ℕ) :
    0≤(rated n*plus) (p^(k+1)) := by
  induction k with
  | zero =>
    rw [rated_first hp ho,rated_bad_one hp ho hm]
    split <;> norm_num
  | succ k ih =>
    rw [rated_red_next hp ho]
    cases k with
    | zero =>
      rw [rated_first hp ho,rated_bad_one hp ho hm,
        rated_bad_two hp ho hm]
      have hh : (2:ℝ)≤p := by exact_mod_cast hp.two_le
      split <;> linarith
    | succ k =>
      rw [rated_bad_last hp ho hm,zero_add]
      apply add_nonneg ih
      cases k with
      | zero => rw [rated_bad_two hp ho hm];split <;> positivity
      | succ k => rw [rated_bad_last hp ho hm]

theorem local_positive (n p k : ℕ) (hp : p.Prime) (hk : 0<k) :
    0≤(rated n*plus) (p^k) := by
  by_cases ho : p%4=3
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases hm : p∣8*n+1
    · exact bad_plus hp ho hm j
    rw [simple_plus hp ho hm]
    exact sub_nonneg.mpr (by exact_mod_cast SplitSieve.bad_roots hp ho n)
  exact rated_regular hp ho n hk

theorem uniform_forecast (n : ℕ) (hx : 0<X) : 1/6≤forecast (rated n) X :=
  forecast_positive (rated_mult n) hx (local_positive n)

end
end A262954.LogMean

