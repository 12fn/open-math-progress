import MassUpper
namespace A270706
open Finset
noncomputable section

lemma hyperbola_sum (K : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ q ∈ Icc 1 K, ∑ i ∈ q.divisorsAntidiagonal, F i.1 i.2 =
    ∑ d ∈ Icc 1 K, ∑ e ∈ Icc 1 (K/d), F d e := by
  rw [sum_sigma',sum_sigma']
  apply sum_bij (fun x _ => ⟨x.2.1,x.2.2⟩)
  · rintro ⟨q,d,e⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    obtain ⟨hd,hh⟩ := Nat.mem_divisorsAntidiagonal.mp h2
    change d*e=q at hd
    subst q
    have hp : 0 < d*e := (mem_Icc.mp h1).1
    have hd := Nat.pos_of_mul_pos_right hp
    have he := Nat.pos_of_mul_pos_left hp
    have hh := (mem_Icc.mp h1).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_right _ he).trans hh⟩,
      mem_Icc.mpr ⟨he,(Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hh)⟩⟩
  · rintro ⟨q,d,e⟩ h ⟨q',d',e'⟩ h' he
    have h1 : d*e=q := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
    have h2 : d'*e'=q' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h').2).1
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    rw [←h1,←h2]
  · rintro ⟨d,e⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    have hd : 0 < d := (mem_Icc.mp h1).1
    have he : 0 < e := (mem_Icc.mp h2).1
    have hh : e ≤ K/d := (mem_Icc.mp h2).2
    have hp := Nat.mul_pos hd he
    refine ⟨⟨d*e,d,e⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩,rfl⟩
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hh
  · intros; rfl

lemma expanded_roots (q n : ℕ) :
    ((rootsAt n q).card:ℝ) ≤
      ∑ i ∈ q.divisorsAntidiagonal, i.1 * |coeffMean n i.1| := by
  by_cases he : 2 ∣ q
  · have hz : rootsAt n q = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have hd := (mem_filter.mp hi).2
      have h2 : (2:ℤ) ∣ shift n (i+1) := dvd_trans (by exact_mod_cast he) hd
      have := shift_mod n (i+1)
      omega
    rw [hz,card_empty,Nat.cast_zero]
    exact sum_nonneg fun _ _ => by positivity
  rw [Nat.sum_divisorsAntidiagonal (fun d _ => d*|coeffMean n d|),←prim_sum]
  refine sum_le_sum fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have ho : ¬ 2 ∣ d := fun h => he (h.trans (Nat.mem_divisors.mp hd).1)
  have hχ : |(chi d:ℝ)| = 1 := by unfold chi; split_ifs <;> norm_num <;> omega
  rw [coeffMean,abs_div,Nat.abs_cast,abs_mul,hχ,one_mul,mul_div_cancel₀ _
    (by positivity : (d:ℝ) ≠ 0)]
  exact le_abs_self _

lemma root_sum {K H : ℕ} (hk : 2 ≤ K) (hh : H ≤ K) (n : ℕ) :
    ∑ q ∈ Icc 1 H, ((rootsAt n q).card:ℝ) ≤ H * penalty K := by
  apply le_trans (sum_le_sum fun q _ => expanded_roots q n)
  rw [hyperbola_sum H (fun d _ => d*|coeffMean n d|)]
  have h := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (le_refl 1) hh)
    (f := fun d => |coeffMean n d|) (by intros; exact abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans (coeff_l1 hk n)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self H d) (abs_nonneg _)

end
end A270706
