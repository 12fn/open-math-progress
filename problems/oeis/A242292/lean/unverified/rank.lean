import encode
namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] {D : ℕ}

def combo (W : U → V → ℝ) (a : U → Fin (2^D)) (j : V) : ℝ :=
  ∑ i, ((a i).val:ℝ)*W i j

omit [Fintype V] in
theorem combo_nonneg {W : U → V → ℝ} (hw : ∀ i j, 0 ≤ W i j) (a : U → Fin (2^D)) (j : V) :
    0 ≤ combo W a j :=
  sum_nonneg fun i _ => mul_nonneg (by positivity) (hw _ _)

omit [Fintype V] in
theorem combo_lt {W : U → V → ℝ} (hw : ∀ i j, W i j ≤ ((2:ℝ)^D)^6)
    (hc : Fintype.card U ≤ 2^D) (hd : 0 < D) (a : U → Fin (2^D)) (j : V) :
    ((2:ℝ)^D)^3 * combo W a j < ((2:ℝ)^D)^12 := by
  let B := (2:ℝ)^D
  have hh : 1 < B := one_lt_pow₀ (by norm_num) hd.ne'
  have hu : (Fintype.card U:ℝ) ≤ B := by unfold B; exact_mod_cast hc
  have he : combo W a j ≤ B^8 := by
    refine (sum_le_card_nsmul _ _ (B*B^6) ?_).trans ?_
    · intro i _
      have ha : ((a i).val:ℝ) ≤ B := by unfold B; exact_mod_cast (a i).isLt.le
      exact (mul_le_mul_of_nonneg_left (hw i j) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring)
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B^3)).trans_lt
  rw [← pow_add]
  exact pow_lt_pow_right₀ hh (by decide)

theorem combo_collision {W : U → V → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hw' : ∀ i j, W i j ≤ ((2:ℝ)^D)^6) (hc : Fintype.card U ≤ 2^D) (hd : 0 < D)
    (hdim : 12*Fintype.card V < Fintype.card U) :
    ∃ a b : U → Fin (2^D), a ≠ b ∧ ∀ j, ((2:ℝ)^D)^3 * |combo W a j-combo W b j| ≤ 1 := by
  classical
  let B := (2:ℝ)^D
  let F (a : U → Fin (2^D)) (j : V) : Fin ((2^D)^12) := ⟨⌊B^3*combo W a j⌋₊,by
    apply (Nat.floor_lt (mul_nonneg (by positivity) (combo_nonneg hw _ _))).mpr
    unfold B
    push_cast
    exact combo_lt hw' hc hd a j⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by
      rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hdim hd))
  refine ⟨a,b,hab,fun j => ?_⟩
  have h : ⌊B^3*combo W a j⌋₊ = ⌊B^3*combo W b j⌋₊ := congrArg Fin.val (congrFun he j)
  have h1 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ B^3) (combo_nonneg hw a j))
  have h2 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ B^3) (combo_nonneg hw b j))
  have h3 := Nat.lt_floor_add_one (B^3*combo W a j)
  have h4 := Nat.lt_floor_add_one (B^3*combo W b j)
  rw [h] at h1 h3
  change B^3 * _ ≤ _
  rw [← abs_of_nonneg (by positivity : 0 ≤ B^3),← abs_mul,mul_sub,abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]


theorem rank_drop {W : U → V → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hw' : ∀ i j, W i j ≤ ((2:ℝ)^D)^6) (hc : Fintype.card U ≤ 2^D) (hd : 0 < D)
    (hdim : 12*Fintype.card V < Fintype.card U) :
    ∃ c : U → ℤ, c ≠ 0 ∧ ∀ (z : U → ℕ) (u : V → ℝ),
    (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) →
    (∀ i, ((2:ℝ)^D)^5 * |(z i:ℝ) - ∑ j, W i j * u j| ≤ 1) →
    ∑ i, c i * (z i:ℤ) = 0 := by
  obtain ⟨a,b,hab,he⟩ := combo_collision hw hw' hc hd hdim
  refine ⟨fun i => ((a i).val:ℤ) - (b i).val,?_,?_⟩
  · intro h
    apply hab
    funext i
    exact Fin.ext (Int.ofNat_injective (sub_eq_zero.mp (congrFun h i)))
  intro z u hu hu' hz
  let B := (2:ℝ)^D
  have hU : (Fintype.card U:ℝ) ≤ B := by unfold B; exact_mod_cast hc
  have hV : (Fintype.card V:ℝ) ≤ B := by
    unfold B; exact_mod_cast (show Fintype.card V ≤ 2^D by omega)
  have hnear (d : U → Fin (2^D)) :
      B^8 * |((∑ i, ((d i).val:ℤ) * z i:ℤ):ℝ) - ∑ j, combo W d j * u j| ≤ B^5 := by
    push_cast
    unfold combo
    simp only [sum_mul]
    rw [sum_comm (s := univ (α := V)), ← sum_sub_distrib,
      show B^8 = B^3 * B^5 by ring, mul_assoc]
    suffices h : B^5 * |∑ i, (((d i).val:ℝ) * z i -
        ∑ j, ((d i).val:ℝ)*W i j*u j)| ≤ B^2 from
      (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ B ?_).trans ?_
    · intro i _
      simp only [mul_assoc, ← mul_sum, ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d i).val)]
      rw [mul_left_comm]
      have h1 : ((d i).val:ℝ) ≤ B := by unfold B; exact_mod_cast (d i).isLt.le
      exact (mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _)).trans (by simpa using h1)
    rw [card_univ,nsmul_eq_mul,sq]; exact mul_le_mul_of_nonneg_right hU (by positivity)
  simp only [sub_mul,sum_sub_distrib,sub_eq_zero]
  apply same_integer (by unfold B; exact_mod_cast (Nat.le_self_pow hd.ne' 2) : 2 ≤ B)
    (hnear a) (hnear b)
  rw [← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
  · intro j _
    rw [← sub_mul,abs_mul,abs_of_nonneg (hu j),← mul_assoc]
    exact mul_le_one₀ (he j) (hu _) (hu' _)
  rw [card_univ,nsmul_eq_mul,mul_one]; exact hV

end
end PrimeCollision.RealGrid
