import Quiet
namespace A270706.Fine
open Finset Real Filter Smooth
noncomputable section
set_option exponentiation.threshold 5000

lemma G_le {X : ℕ} (h : 1 ≤ X) : G (X+1) ≤ 128*X^4 := by
  unfold G
  calc
    _ ≤ 4*(2*X)^3*(4*X) := by gcongr <;> omega
    _ = _ := by ring

lemma below {r : ℕ} (hr : 12000 ≤ r) : 128*(r^405)^4 ≤ r^1630 := by
  have hr' : 0 < r := by omega
  rw [←pow_mul,show 1630 = 10 + 405*4 by decide,pow_add]
  exact Nat.mul_le_mul_right _ (le_trans (by omega : 128 ≤ r) (Nat.le_self_pow (by decide) _))

def boundD (m : ℕ) := Nat.sqrt (3*m/2)

lemma boundD_sq {m : ℕ} (hm : 12000 ≤ m) :
    4*m ≤ 3*(boundD m)^2 ∧ 2*(boundD m)^2 ≤ 3*m := by
  have h1 : (boundD m)^2 ≤ 3*m/2 := by rw [sq];exact Nat.sqrt_le _
  have h2 : 3*m/2 < (boundD m+1)^2 := by rw [sq];exact Nat.lt_succ_sqrt _
  have h3 : 40 ≤ boundD m := by by_contra! h; nlinarith [Nat.mod_add_div (3*m) 2, Nat.mod_lt (3*m) (by decide : 0<2)]
  constructor
  · have h : 3*m < 2*(boundD m+1)^2 := by omega
    nlinarith [sq_nonneg (boundD m-20:ℤ),Nat.mul_le_mul_left (boundD m) h3]
  · omega

lemma setup {m r : ℕ} (hr : 12000 ≤ r) (hm : r^1630 ≤ m) :
    r^405 ≤ boundD m ∧ (boundD m)^2 ≤ 2*m ∧
    ∀ n, 3*m ≤ 4*n → n < m → window n (r^405) (boundD m) ∧ 3*(r^405)^4 ≤ n := by
  have hm0 := hr.trans ((Nat.le_self_pow (by decide : 1630 ≠ 0) r).trans hm)
  obtain ⟨hl,hu⟩ := boundD_sq hm0
  have hD : 0 < boundD m := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hl;omega
  have hx := (below hr).trans hm
  have h1 : 1 ≤ r^405 := pow_pos (show 0 < r by omega) 405
  have h2 := (G_le h1).trans hx
  have h3 : (r^405)^2 ≤ (r^405)^4 := Nat.pow_le_pow_right h1 (by decide)
  refine ⟨?_,by omega,?_⟩
  · nlinarith
  intro n hn hn'
  exact ⟨⟨hD,by omega,by omega⟩,by omega⟩

lemma tau_small :
    ∀ᶠ r : ℕ in atTop, (tauMax (r^405):ℝ) ≤ r := by
  obtain ⟨C,hC,hc⟩ := divisor_growth (by norm_num : (0:ℝ)<1/3260)
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (C^2)),eventually_ge_atTop 12000]
    with r hr hr'
  have hpos : 0 < r := by omega
  have hs : C ≤ (r:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hr
  suffices tauMax (r^405) ≤ r by exact_mod_cast this
  rw [tauMax,Finset.sup_le_iff]
  intro i hi
  by_cases h0 : i = 0
  · simp [h0]
  have hh : i ≤ r^1630 :=
    (Nat.le_of_lt_succ (mem_range.mp hi)).trans ((G_mono (Nat.le_succ _)).trans
      ((G_le (pow_pos hpos 405)).trans (below hr')))
  rw [← Nat.cast_le (α := ℝ)]
  apply (hc i (by omega)).trans
  have ha : (i:ℝ) ≤ (r:ℝ)^1630 := by exact_mod_cast hh
  apply (mul_le_mul hs (Real.rpow_le_rpow (by positivity) ha (by norm_num :
    (0:ℝ) ≤ 1/3260)) (by positivity) (by positivity)).trans
  rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_add (by positivity),
    show (1/2:ℝ)+↑(1630:ℕ)*(1/3260)=1 by norm_num,Real.rpow_one]

end
end A270706.Fine
