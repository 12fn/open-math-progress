import LogRoots

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem rated_regular (hp : p.Prime) (ho : p%4≠3) (n : ℕ) (hk : 0<k) :
    0≤(rated n*plus) (p^k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [conv_const hp plus_mult.1 (fun i hi => plus_pow hp hi),if_neg ho,zero_mul,add_zero,
    rated_apply,wt_apply hp hk,if_neg (fun h => ho h.1)]
  have he : 0 ≤ signOdd p := by rw [sign_res,if_neg ho];split <;> norm_num
  exact mul_nonneg (pow_nonneg he _) (Nat.cast_nonneg _)

theorem rated_red (hp : p.Prime) (ho : p%4=3) (n k : ℕ) :
    (rated n*plus) (p^(k+1)) =
      rated n (p^(k+1))+2*∑ j∈range (k+1), rated n (p^j) := by
  rw [conv_const hp plus_mult.1 (fun i hi => plus_pow hp hi),if_pos ho]

theorem rated_red_next (hp : p.Prime) (ho : p%4=3) (n k : ℕ) :
    (rated n*plus) (p^(k+2)) =
      (rated n*plus) (p^(k+1)) + (rated n (p^(k+2))+rated n (p^(k+1))) := by
  rw [rated_red hp ho,rated_red hp ho,sum_range_succ _ (k+1)]
  ring

theorem rated_first (hp : p.Prime) (ho : p%4=3) (n : ℕ) :
    (rated n*plus) (p^(0+1)) = rated n (p^1)+2 := by
  rw [rated_red hp ho,sum_range_one,pow_zero,(rated_mult n).1,mul_one]

theorem rated_simple (hp : p.Prime) (ho : p%4=3) (hm : ¬p∣8*n+1) (k : ℕ) :
    rated n (p^(k+1)) = (-1:ℝ)^(k+1)*(blocked n p).card := by
  have ha : ¬adjust n p := fun h => hm ((dvd_pow_self _ (by decide : 2≠0)).trans h.2)
  rw [rated_apply,wt_apply hp (Nat.succ_pos _),if_neg ha,sign_res,if_neg (by omega),
    if_pos ho,roots_simple hp (by omega) hm]

theorem simple_plus (hp : p.Prime) (ho : p%4=3) (hm : ¬p∣8*n+1) (k : ℕ) :
    (rated n*plus) (p^(k+1)) = 2-(blocked n p).card := by
  induction k with
  | zero => rw [rated_first hp ho,rated_simple hp ho hm 0];ring
  | succ k ih =>
    rw [rated_red_next hp ho,ih,rated_simple hp ho hm (k+1),rated_simple hp ho hm k,
      pow_succ _ (k+1)]
    ring

end
end A262954.LogMean

