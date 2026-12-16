import OrB
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

def W (N h : ℕ) : ℝ := Real.sqrt (N.choose h)
def Z (N : ℕ) := Real.sqrt ((2:ℝ)^N)
def H (N : ℕ) := Real.sqrt ((17/10:ℝ)^N)

theorem wp (hh : h ≤ N) : 0 < W N h := by
  unfold W
  have := Nat.choose_pos hh
  positivity
theorem ws (N i : ℕ) : W N i ^ 2 = N.choose i := Real.sq_sqrt (by positivity)
theorem zp (N : ℕ) : 0 < Z N := by unfold Z; positivity
theorem hp (N : ℕ) : 0 < H N := by unfold H; positivity

theorem p_bound (he : e ≤ N) (hh : h ≤ N) :
    W N e * ‖(P N e).coeff h‖ ≤ Z N * W N h := by
  apply le_of_sq_le_sq _ (mul_nonneg (zp N).le (wp hh).le)
  rw [mul_pow,mul_pow,ws,ws,Z,Real.sq_sqrt (by positivity),← ortho hh]
  exact Finset.single_le_sum (f:=fun i => (N.choose i:ℝ)*‖(P N i).coeff h‖^2)
    (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))

theorem t_bound {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1/136)
    (hi : i ≤ N) (hh : h ≤ N) :
    W N i * ‖(T N i a b).coeff h‖ * 72^i ≤ H N * W N h * 72^h := by
  have x := congrArg (fun z : ℂ => ‖z‖) (reciprocal hi a b h)
  simp only [norm_mul,Complex.norm_natCast] at x
  have hq := qpos
  have hpp := ppos
  have f := forward ha hb hi h
  rw [div_pow q,div_pow p,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at f
  have g := mul_le_mul_of_nonneg_left (backward ha hb hh i)
    (show (0:ℝ) ≤ N.choose h by positivity)
  rw [← mul_assoc,← x] at g
  have fg := mul_le_mul f g (by positivity) (by positivity)
  apply le_of_sq_le_sq _ (by have := hp N; have := wp hh; positivity)
  rw [mul_pow,mul_pow,mul_pow,mul_pow,ws,ws,H,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < q^h*p^i by positivity)
  have y := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (1001/1000)*(1698/1000))
    (by norm_num : (1001/1000:ℝ)*(1698/1000) ≤ 17/10) N
  rw [mul_pow] at y
  refine (le_of_eq ?_).trans (fg.trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right y (by positivity : (0:ℝ) ≤ N.choose h))
      (by positivity : (0:ℝ) ≤ (72^h)^2)) (by positivity))))
  · simp only [mul_pow]; ring
  · simp only [mul_pow]; ring

theorem homogenize (he : e ≤ N) (x y : ℂ[X]) (hy : y ≠ 0) :
    ∑ i ∈ Finset.range (N+1), C ((P N e).coeff i) * (x^i*y^(N-i)) =
      (y-x)^e * (y+x)^(N-e) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s:={z : ℂ | y.eval z ≠ 0}) _ (by
    have h : {z : ℂ | y.eval z ≠ 0} = (y.roots.toFinset : Set ℂ)ᶜ := by
      ext z
      simp [mem_roots hy]
    rw [h]
    exact (Finset.finite_toSet _).infinite_compl)
  intro z hz
  change y.eval z ≠ 0 at hz
  change eval z _ = eval z _
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_sub,eval_add]
  have hd := degree_block he 1 (-1) 1 1
  change (P N e).natDegree ≤ N at hd
  calc
    _ = (P N e).eval (x.eval z / y.eval z) * y.eval z ^ N := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [div_pow,show y.eval z ^ N = y.eval z ^ i * y.eval z ^ (N-i) by
        rw [← pow_add,Nat.add_sub_of_le a]]
      field_simp
    _ = _ := by
      rw [p_eval,show y.eval z ^ N = y.eval z ^ e * y.eval z ^ (N-e) by
        rw [← pow_add,Nat.add_sub_of_le he],mul_mul_mul_comm,← mul_pow,← mul_pow]
      field_simp

theorem transfer (he : e ≤ N) (h : ℕ) (A : ℂ) (ha : (1+A)/2 ≠ 0) :
    A^e * (P N e).coeff h =
      ∑ i ∈ Finset.range (N+1), (P N e).coeff i *
        (T N i ((1+A)/2) ((1-A)/2)).coeff h := by
  let a := (1+A)/2
  let b := (1-A)/2
  have yn : lin a b ≠ 0 := by
    intro e
    have q := congrArg (eval 0) e
    simp [lin] at q
    exact ha q
  have g := homogenize he (lin b a) (lin a b) yn
  have sub : lin a b - lin b a = C A * lin 1 (-1) := by
    rw [lin,lin,lin,show a = b + A by unfold a b;ring,map_add]
    simp only [map_neg,map_one];ring
  have add : lin a b + lin b a = lin 1 1 := by
    rw [lin,lin,lin,show a = 1-b by unfold a b;ring,map_sub]
    ring
  rw [sub,add,mul_pow,← map_pow,mul_assoc] at g
  have u := congrArg (fun p : ℂ[X] => p.coeff h) g
  simp only [finsetSum_coeff,coeff_C_mul] at u
  exact u.symm

end
end OMA.A274721.Rotation
