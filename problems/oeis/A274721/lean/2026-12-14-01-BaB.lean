import BaA
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem telescope (hn : N+1 = 92*Q) (h k : ℕ) (hh : h+k ≤ N) :
    W N (h+k)^2 = W N h^2 * ∏ u ∈ Finset.range k, ratio Q (h+u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,choose_step hn _ (by omega),ih (by omega),
      Finset.prod_range_succ,mul_assoc]

def box (Q i : ℕ) : ℝ := ∏ v : Fin Q, ∏ u : Fin Q, ratio Q (i*Q+v.val+u.val)

theorem line_box (hn : N+1 = 92*Q) (hi : i < 45) :
    line N Q (i+1)^2 = line N Q i^2 * box Q i := by
  rw [line,line,box,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have a := Nat.mul_le_mul_right Q (show i+2 ≤ 92 by omega)
  rw [Nat.add_mul] at a
  rw [Nat.add_mul,one_mul,Nat.add_right_comm,
    Fin.prod_univ_eq_prod_range (fun u => ratio Q (i*Q+v.val+u)),
    telescope hn _ _ (by omega)]

theorem box_bound (hq : 0 < Q) (hi : i < 45) :
    ((((91-i:ℕ):ℝ)/(i+1))^(Q*Q)) ≤ box Q i := by
  have hp (v u : Fin Q) : 0 ≤ ratio Q (i*Q+v.val+u.val) := by
    have a := Nat.mul_le_mul_right Q (show i+2 ≤ 92 by omega)
    rw [Nat.add_mul] at a
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show i*Q+v.val+u.val+1 ≤ 92*Q by omega))
  apply le_of_sq_le_sq _ (Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun u _ => hp v u)
  have t : box Q i = ∏ v : Fin Q, ∏ u : Fin Q, ratio Q (i*Q+v.rev.val+u.rev.val) := by
    rw [box,← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin Q))
      (fun v => ∏ u : Fin Q, ratio Q (i*Q+v.val+u.val))]
    apply Finset.prod_congr rfl
    intro v _
    exact (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin Q))
      (fun u => ratio Q (i*Q+v.rev.val+u.val))).symm
  change _ ≤ box Q i ^ 2
  rw [sq (box Q i),t]
  conv_rhs => lhs; rw [← t,box]
  rw [← Finset.prod_mul_distrib,← pow_mul,Nat.mul_comm _ 2,pow_mul,pow_mul]
  let c := (((91-i:ℕ):ℝ)/(i+1))^2
  have p : (c^Q)^Q = ∏ _ : Fin Q, ∏ _ : Fin Q, c := by simp
  rw [p]
  apply Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
  intro v _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun u _ => ratio_pair hq hi v u)

def value : ℕ → ℕ
  | 0 => 1
  | i+1 => value i * (91-i) / (i+1)

set_option maxHeartbeats 1000000 in
theorem val_test : ∀ i : Fin 46, 0 < value i.val ∧
    value (i.val+1) * (i.val+1) = value i.val * (91-i.val) := by
  decide +kernel

end
end OMA.A274721.Bands
