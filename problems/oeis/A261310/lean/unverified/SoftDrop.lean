import SoftLayers
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {A W b n d k j v : ℕ}


def sqTotal (v : ℕ) := v*(v+1)*(2*v+1)

theorem sqTotal_step (v : ℕ) : sqTotal (v+1) = sqTotal v + 6*(v+1)^2 := by
  unfold sqTotal;ring

theorem sqTotal_mono : Monotone sqTotal := by
  intro a b hab
  exact Nat.mul_le_mul (Nat.mul_le_mul hab (by omega)) (by omega)

theorem layer_sum_bound (f : ℕ → ℕ) (hf : ∀ j, j+10 ≤ v → (v-j)^2 ≤ 25*f j) :
    sqTotal v ≤ 1710 + 150*∑ j ∈ range v, f j := by
  have aux (t : ℕ) :
      sqTotal v ≤ sqTotal (max (v-t) 9) + 150*∑ j ∈ range t, f j := by
    induction t with
    | zero =>
      rw [sum_range_zero,mul_zero,add_zero]
      exact sqTotal_mono (by omega)
    | succ t ih =>
      rw [sum_range_succ]
      by_cases ht : t+10 ≤ v
      · have hh := sqTotal_step (v-(t+1))
        rw [show v-(t+1)+1=v-t by omega] at hh
        rw [max_eq_left (by omega)] at ih ⊢
        have := hf _ ht
        omega
      · rw [max_eq_right (by omega)] at ih ⊢
        omega
  simpa only [Nat.sub_self,max_eq_right (Nat.zero_le 9),show sqTotal 9=1710 by decide] using aux v

theorem soft_size_math {m : ℕ} (_ha : 1 ≤ A) (_hw : 0 < W)
    (hd : 2^(v+13)*(A*W) <
      2^(5*(max m.sqrt 2 + 1)+1) * (64*(A*W)*2^(j+1))) (hj : j+10 ≤ v) :
    (v-j)^2 ≤ 25*m := by
  have hh : 2^(v+13) < 2^(5*(max m.sqrt 2+1)+1+6+(j+1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=A*W)
    rw [pow_add _ _ (j+1),pow_add 2 (5*(max m.sqrt 2+1)+1) 6]
    refine hd.trans_eq ?_
    rw [show (2:ℕ)^6=64 by decide]
    ac_rfl
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  have hm : v-j ≤ 5*m.sqrt := by omega
  apply (Nat.pow_le_pow_left hm 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_sqrt'.mp le_rfl)

theorem Cycle.soft_impossible (h : Cycle b n) (hc : ¬(X n).Prime) (hb : B b ≤ W)
    (ha : 1 ≤ A) (hd : 2^(v+13)*(A*W) ≤ X b) (hv : 1710+150*A < sqTotal v) :
    ¬softLimit b n W A := by
  intro hs
  have hw : 0 < W := by have := h.root112 hc;omega
  have hh : sqTotal v ≤ 1710+150*massLayers b n W v := by
    apply layer_sum_bound
    intro j hj
    exact soft_size_math ha hw (hd.trans_lt ((h.precise_drop _).trans_le
      (Nat.mul_le_mul_left _ (h.soft_expense hc hb hs ha (j+1))))) hj
  have := hs.layers hw v
  omega

end ZeroSpacing

