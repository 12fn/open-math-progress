import LogPositive

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def adjust (n p : ℕ) := p%4=3 ∧ p^2∣8*n+1
def cutCoeff (k : ℕ) : ℝ := if k=1 then -2 else if k=2 then 1 else 0
def weight (n : ℕ) := makeAF fun p k => if adjust n p then cutCoeff k else signOdd p^k

theorem wt_mult (n : ℕ) : (weight n).IsMultiplicative := af_mult _
theorem wt_apply (hp : p.Prime) (hk : 0<k) (n : ℕ) :
    weight n (p^k) = if adjust n p then cutCoeff k else signOdd p^k :=
  af_pow hp hk _

def rated (n : ℕ) : AF :=
    ⟨fun d => weight n d * (blocked n d).card,by simp⟩

theorem rated_apply (n d : ℕ) : rated n d=weight n d*(blocked n d).card := rfl

theorem rated_mult (n : ℕ) : (rated n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [rated_apply,(wt_mult n).1,Local.blocked_one,Nat.cast_one,mul_one],?_⟩
  intro d e hd he hc
  rw [rated_apply,rated_apply,rated_apply,(wt_mult n).map_mul_of_coprime hc,
    Local.blocked_mul (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he) hc,Nat.cast_mul]
  ring

theorem roots_simple (hp : p.Prime) (ho : p≠2) (hm : ¬p∣8*n+1) (k : ℕ) :
    (blocked n (p^(k+1))).card = (blocked n p).card := by
  induction k with
  | zero => rw [pow_one]
  | succ k ih =>
    rw [pow_succ _ (k+1),← ih]
    have ht := Wide.root_sum (f:=fun _ => (1:ℂ)) (fun _ _ _ => rfl)
      (fun _ hx => Wide.children_simple hp ho (dvd_pow_self p (Nat.succ_ne_zero k)) hm hx)
    simpa using ht

theorem roots_bad (hp : p.Prime) (ho : p≠2) (hm : p∣8*n+1) :
    blocked n p={0} := by
  ext x
  rw [blocked,mem_filter,mem_range,mem_singleton]
  constructor
  · rintro ⟨hx,he⟩
    have hd := Wide.root_zero hp ho (dvd_refl _) hm he
    exact Nat.eq_zero_of_dvd_of_lt hd hx
  rintro rfl
  refine ⟨hp.pos,?_⟩
  rw [zero_pow (by decide : 4≠0),mul_zero]
  exact (Nat.modEq_zero_iff_dvd.mpr hm).symm

theorem roots_once (hp : p.Prime) (ho : p≠2) (hm : p∣8*n+1) (h₂ : ¬p^2∣8*n+1) (k : ℕ) :
    blocked n (p^(k+2)) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have he := (mem_filter.mp hx).2
  have hd := Wide.root_zero hp ho (dvd_pow_self _ (by omega)) hm he
  have hq := pow_dvd_pow p (show 2≤k+2 by omega)
  exact h₂ ((he.dvd_iff hq).mp (dvd_mul_of_dvd_right
    ((pow_dvd_pow p (by decide : 2≤4)).trans (pow_dvd_pow_of_dvd hd 4)) _))

theorem roots_square (hp : p.Prime) (ho : p≠2) (hm : p^2∣8*n+1) :
    (blocked n (p^2)).card = p := by
  have he : p∣8*n+1 := (dvd_pow_self _ (by decide : 2≠0)).trans hm
  have hh (x) (hx : x∈blocked n p) : (Wide.children n p p x).card=p := by
    rw [roots_bad hp ho he,mem_singleton] at hx
    subst x
    rw [Wide.children,filter_true_of_mem,card_range]
    intro i _
    have hd : p^2∣8*(0+p*i)^4 := dvd_mul_of_dvd_right
      ((pow_dvd_pow p (by decide : 2≤4)).trans (pow_dvd_pow_of_dvd
        (show p∣0+p*i by simp) 4)) _
    rw [sq] at hm hd
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hm).symm
  have ht := Wide.root_sum (f:=fun _ => (1:ℂ)) (fun _ _ _ => rfl) hh
  simpa [sq,roots_bad hp ho he] using ht

end
end A262954.LogMean

