import SvC
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}
theorem block_subst (a b c f : ℂ) (he : e ≤ N) (x y : ℂ[X]) (hy : y ≠ 0) :
    ∑ i ∈ Finset.range (N+1), C ((Rotation.block N e a b c f).coeff i) * (x^i*y^(N-i)) =
      (C a * y+C b * x)^e * (C c * y+C f * x)^(N-e) := by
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
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add]
  have hd := degree_block he a b c f
  change (Rotation.block N e a b c f).natDegree ≤ N at hd
  calc
    _ = (Rotation.block N e a b c f).eval (x.eval z / y.eval z) * y.eval z ^ N := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [div_pow,show y.eval z ^ N = y.eval z ^ i * y.eval z ^ (N-i) by
        rw [← pow_add,Nat.add_sub_of_le a]]
      field_simp
    _ = _ := by
      simp only [Rotation.block,lin,eval_mul,eval_pow,eval_add,eval_C,eval_X]
      rw [show y.eval z ^ N = y.eval z ^ e * y.eval z ^ (N-e) by
        rw [← pow_add,Nat.add_sub_of_le he],mul_mul_mul_comm,← mul_pow,← mul_pow]
      field_simp


theorem repl {u w : ℂ} (hu : conj u*u+conj w*w=1) (a b : ℂ) :
    C (a*u+b*w)*lin (conj u) (conj w) + C (-a*conj w+b*conj u)*lin (-w) u =
    lin a b := by
  have g := congrArg (C : ℂ →+* ℂ[X]) hu
  simp only [lin,map_add,map_mul,map_one,map_neg] at g ⊢
  linear_combination (C a + C b * X) * g

theorem product_formula {u w : ℂ} (hu : conj u*u+conj w*w=1)
    (a b c f : ℂ) (hi : i ≤ N) (h : ℕ) :
    (Rotation.block N i a b c f).coeff h =
      ∑ j : Fin (N+1),
        (Rotation.block N i (a*u+b*w) (-a*conj w+b*conj u) (c*u+f*w) (-c*conj w+f*conj u)).coeff j.val *
        (Rotation.block N j.val (-w) u (conj u) (conj w)).coeff h := by
  have hn : lin (conj u) (conj w) ≠ 0 := by
    intro he
    have h0 := congrArg (eval 0) he
    have h1 := congrArg (eval 1) he
    simp [lin] at h0
    simp [lin,h0] at h1
    simp [h0,h1] at hu
  have g := block_subst (a*u+b*w) (-a*conj w+b*conj u) (c*u+f*w) (-c*conj w+f*conj u)
    hi (lin (-w) u) (lin (conj u) (conj w)) hn
  rw [repl hu,repl hu] at g
  have v := congrArg (fun p : ℂ[X] => p.coeff h) g
  simp only [finsetSum_coeff,coeff_C_mul] at v
  rw [Fin.sum_univ_eq_sum_range (fun j => (Rotation.block N i (a*u+b*w)
    (-a*conj w+b*conj u) (c*u+f*w) (-c*conj w+f*conj u)).coeff j *
      (Rotation.block N j (-w) u (conj u) (conj w)).coeff h)]
  exact v.symm

theorem comp_coeff (p : ℂ[X]) (x : ℂ) (h : ℕ) :
    (p.comp (C x * X)).coeff h = p.coeff h * x^h := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,
      ← mul_assoc,← map_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow]
    split <;> simp_all

theorem scaling (N i h : ℕ) (a b : ℂ) :
    (96:ℂ)^i * (T N i a b).coeff h =
    (Rotation.block N i (96*b) a a (b/96)).coeff h * 96^h := by
  let g := Rotation.block N i (96*b) a a (b/96)
  have t : C ((96:ℂ)^i) * T N i a b = g.comp (C 96 * X) := by
    simp only [g,Rotation.block,T,mul_comp,pow_comp]
    simp only [lin,add_comp,mul_comp,C_comp,X_comp,map_mul]
    have h1 : C (b/96) * (C (96:ℂ) * X) = C b * X := by rw [← mul_assoc,← map_mul]; norm_num
    rw [h1]
    rw [map_pow,← mul_assoc,← mul_pow]
    congr 2
    ring
  have e := congrArg (fun p : ℂ[X] => p.coeff h) t
  rw [coeff_C_mul] at e
  exact e.trans (comp_coeff _ _ _)

end
end OMA.A274721.Split
