import CleanPressure

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def surplus (n : ℕ) := unram n*plus

theorem surplus_mult (n : ℕ) : (surplus n).IsMultiplicative := (unram_mult n).mul plus_mult
theorem surplus_nn (n d : ℕ) : 0≤ surplus n d := unram_nn n d

theorem surplus_fresh (hp : p.Prime) (hm : ¬ p∣8*n+1) (hk : 0<k) :
    surplus n (p^k)=(rated n*plus) (p^k) := by
  have hc := hp.coprime_iff_not_dvd.mpr hm
  rw [surplus,conv_pow hp,conv_pow hp]
  refine sum_congr rfl fun j _ => ?_
  rw [unram_apply,if_pos (hc.pow_left j)]

theorem surplus_old (hp : p.Prime) (hm : p∣8*n+1) (hk : 0<k) :
    surplus n (p^k) = if p%4=3 then 2 else 0 := by
  rw [surplus,conv_pow hp,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · rw [pow_zero,(unram_mult n).1,one_mul,Nat.sub_zero,plus_pow hp hk]
  intro i _ hi
  have h : ¬(p^i).Coprime (8*n+1) := fun hc =>
    (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (dvd_pow_self _ hi))) hm
  rw [unram_apply,if_neg h,zero_mul]

theorem surplus_at (hp : p.Prime) (n k : ℕ) :
    surplus n (p^(k+1)) =
    if p∣8*n+1 then (if p%4=3 then 2 else 0) else
    if p%4=3 then (2:ℝ)-(blocked n p).card else
    if p=2 then 0 else ((blocked n p).card:ℝ) := by
  split
  next hm => exact surplus_old hp hm (Nat.succ_pos _)
  next hm =>
    rw [surplus_fresh hp hm (Nat.succ_pos _)]
    split
    next hr => exact simple_plus hp hr hm k
    next hr =>
      rw [conv_const hp plus_mult.1 (fun i hi => plus_pow hp hi),if_neg hr,zero_mul,add_zero,
        rated_apply,wt_apply hp (Nat.succ_pos _),if_neg (fun h => hr h.1)]
      split
      next he =>
        subst p
        norm_num [sign_res]
      next he =>
        have ho := hp.eq_two_or_odd.resolve_left he
        rw [sign_res,if_pos (by omega),one_pow,one_mul,roots_simple hp he hm]

theorem surplus_const (hp : p.Prime) (hk : 0<k) (n : ℕ) :
    surplus n (p^k)=surplus n p := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa only [zero_add,pow_one] using (surplus_at hp n j).trans (surplus_at hp n 0).symm

theorem surplus_le (hp : p.Prime) (n : ℕ) : surplus n p ≤ 4 := by
  have hh := surplus_at hp n 0
  rw [zero_add,pow_one] at hh
  rw [hh]
  split_ifs <;> first | norm_num1 | skip
  · linarith [Nat.cast_nonneg (α:=ℝ) (blocked n p).card]
  · have h₂ : p≠2 := by assumption
    have h₄ : (blocked n p).card ≤ 4 := by
      simpa using Local.root_bound (k:=1) hp h₂ n 0 (by decide)
    exact_mod_cast h₄

end
end A262954.LogMean

