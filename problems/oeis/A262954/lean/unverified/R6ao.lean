import R6an
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

theorem interval_upper (hu : 0 ≤ u) (hv : u ≤ v)
    (hp : ∀ p ∈ P, p.Prime ∧ u < Real.log p ∧ Real.log p ≤ v) :
    (∑ p ∈ P, rate p)*u ≤ 1.5*(v-u)+500 := by
  have h₁ := edge_spec hu
  have h₂ := edge_spec (hu.trans hv)
  have hm : edge u ≤ edge v := Nat.floor_mono (Real.exp_le_exp.mpr hv)
  have ht : P ⊆ Ioc (edge u) (edge v) := by
    intro p h
    obtain ⟨hp,ha,hb⟩ := hp p h
    have h₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    rw [mem_Ioc,edge,edge,Nat.le_floor_iff (Real.exp_pos _).le,
      ← not_le,Nat.le_floor_iff (Real.exp_pos _).le]
    exact ⟨not_le.mpr ((Real.lt_log_iff_exp_lt h₀).mp ha),(Real.log_le_iff_le_exp h₀).mp hb⟩
  have he : Icc 1 (edge v) = Icc 1 (edge u) ∪ Ioc (edge u) (edge v) := by ext;simp;omega
  have hd : Disjoint (Icc 1 (edge u)) (Ioc (edge u) (edge v)) := by
    rw [disjoint_left];exact fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Icc.mp ha).2
  have h₃ := (abs_le.mp (lambda_sum h₂.1)).2
  rw [he,sum_union hd] at h₃
  have hl : ∑ p ∈ Ioc (edge u) (edge v), lambda p ≤ 1.5*(v-u)+500 := by
    linarith only [h₁.2.1,h₂.2.2,h₃,(abs_le.mp (lambda_sum h₁.1)).1]
  rw [sum_mul]
  apply le_trans _ ((sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => lambda_nn p)).trans hl)
  exact sum_le_sum fun p h => (mul_le_mul_of_nonneg_left (hp p h).2.1.le (rate_nn p)).trans
    (rate_log (hp p h).1)

def charge (l t : ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => charge l t i + ((3/2)*t+1/1000)/(l+i*t)

def band (P : Finset ℕ) (z l b : ℝ) := P.filter fun (p : ℕ) => l*z < Real.log p ∧ Real.log p ≤ b*z

theorem union_rate (B S : Finset ℕ) :
    ∑ p ∈ B ∪ S, rate p ≤ (∑ p ∈ B, rate p) + ∑ p ∈ S, rate p :=
  (le_add_of_nonneg_right (sum_nonneg (s:=B ∩ S) (fun p _ => rate_nn p))).trans_eq
    sum_union_inter

theorem charge_bound {l t : ℚ} (hl : 0 < l) (ht : 0 < t)
    (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) (i : ℕ) :
    ∑ p ∈ band P z l (l+i*(t:ℝ)), rate p ≤ (charge l t i:ℝ) := by
  have hz' : 0 < z := by linarith
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  induction i with
  | zero => simp [band,charge,← not_lt]
  | succ i ih =>
    let a : ℝ := l+i*(t:ℝ)
    let b : ℝ := a+t
    have ha : 0 < a := by unfold a;positivity
    have hb : a*z ≤ b*z := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht'.le) hz'.le
    have he := interval_upper (P:=band P z a b) (by positivity) hb (by
      intro p h
      exact ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
    have hu : ∑ p ∈ band P z a b, rate p ≤ ((3/2)*t+1/1000)/(a:ℝ) := by
      rw [le_div_iff₀ ha]
      apply le_of_mul_le_mul_right _ hz'
      unfold b at he
      linarith only [he,hz]
    have hs : band P z l b ⊆ band P z l a ∪ band P z a b := by
      intro p h
      obtain ⟨hp,hl,hb⟩ := mem_filter.mp h
      rcases le_or_gt (Real.log p) (a*z) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,hl,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hp,h,hb⟩)
    rw [charge]
    push_cast
    rw [show (l:ℝ)+(i+1)*t=b by unfold b a;ring]
    apply (sum_le_sum_of_subset_of_nonneg hs fun p _ _ => rate_nn p).trans
    exact (union_rate _ _).trans (add_le_add ih hu)

end
end Tight
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

theorem band2747 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 2747 4505, rate p ≤ 755/1000 := by
  have ht : charge 2747 ((4505-2747)/16) 16 ≤ 755/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 2747)
    (by norm_num : (0:ℚ) < (4505-2747)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band3242 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 3242 4505, rate p ≤ 499/1000 := by
  have ht : charge 3242 ((4505-3242)/16) 16 ≤ 499/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 3242)
    (by norm_num : (0:ℚ) < (4505-3242)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band1831 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 1831 2253, rate p ≤ 314/1000 := by
  have ht : charge 1831 ((2253-1831)/16) 16 ≤ 314/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 1831)
    (by norm_num : (0:ℚ) < (2253-1831)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band1373 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 1373 1502, rate p ≤ 136/1000 := by
  have ht : charge 1373 ((1502-1373)/16) 16 ≤ 136/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 1373)
    (by norm_num : (0:ℚ) < (1502-1373)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band1099 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 1099 1127, rate p ≤ 38/1000 := by
  have ht : charge 1099 ((1127-1099)/16) 16 ≤ 38/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 1099)
    (by norm_num : (0:ℚ) < (1127-1099)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

end
end Tight

end A262954
