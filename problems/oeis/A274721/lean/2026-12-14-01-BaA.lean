import Check6
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem pair_aux {m x y : ℝ} (hx : 0 < x) (hz : 0 < 2*y-x)
    (hm : 2*y ≤ m) :
    ((m-y)/y)^2 ≤ ((m-x)/x)*((m-(2*y-x))/(2*y-x)) := by
  have hy : 0 < y := by linarith
  rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ m*(m-2*y)*(x-y)^2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  linarith only [h]

def ratio (Q h : ℕ) := ((92*Q:ℕ) - (h+1) : ℝ) / (h+1)

theorem ratio_pair (hq : 0 < Q) (hi : i < 45) (v u : Fin Q) :
    (((91-i:ℕ):ℝ) / (i+1)) ^ 2 ≤
      ratio Q (i*Q+v.val+u.val) * ratio Q (i*Q+v.rev.val+u.rev.val) := by
  let x := i*Q+v.val+u.val+1
  let y := (i+1)*Q
  have xx : 0 < (x:ℝ) := by unfold x; positivity
  have m : 2*y ≤ 92*Q := by
    unfold y
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have rx : i*Q+v.rev.val+u.rev.val+1+x = 2*y := by
    rw [Fin.val_rev,Fin.val_rev]
    unfold x y
    rw [Nat.add_mul]; omega
  have r : ((i*Q+v.rev.val+u.rev.val+1:ℕ):ℝ) = 2*y-x := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast rx
  have g : (0:ℝ) < 2*y-x := by rw [← r]; positivity
  have a : (((91-i:ℕ):ℝ) / (i+1)) = (↑(92*Q:ℕ)-y:ℝ)/y := by
    rw [Nat.cast_sub (by omega)]
    unfold y
    have q : (Q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    ring
  rw [a]
  have p := pair_aux (m:=↑(92*Q:ℕ)) xx g (by exact_mod_cast m)
  rw [← r] at p
  unfold x at p
  push_cast at p
  unfold ratio
  push_cast
  exact p

def line (N Q i : ℕ) : ℝ := ∏ v : Fin Q, W N (i*Q+v.val)

theorem line_pos (_hq : 0 < Q) (hn : N+1 = 92*Q) (hi : i < 92) :
    0 < line N Q i := by
  apply Finset.prod_pos
  intro v _
  apply wp
  have h := Nat.mul_le_mul_right Q (show i+1 ≤ 92 by omega)
  rw [Nat.add_mul] at h
  omega

theorem choose_step (hn : N+1 = 92*Q) (h : ℕ) (hh : h < N) :
    W N (h+1)^2 = W N h^2 * ratio Q h := by
  rw [ws,ws,ratio,← hn,← mul_div_assoc]
  rw [eq_div_iff (by positivity)]
  have e := Nat.choose_succ_right_eq N h
  rw [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub,← Nat.cast_sub hh.le]
  exact_mod_cast e


end
end OMA.A274721.Bands
