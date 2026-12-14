import Clamp
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

theorem flat_abel (h : 0 < a) (h' : a ≤ b)
    (flat : ∀ i, 0 < i → i ≤ a → g i = g a)
    (hb : ∀ i, a ≤ i → i ≤ b → |block f 0 i| ≤ B)
    (hg : ∀ i, a ≤ i → i≤b → 0 ≤ g i)
    (ha : ∀ i, a ≤ i → i< b → g (i+1) ≤ g i) :
    |block (fun d => g d * f d) 0 b| ≤ g (a)*B := by
  let F := block f 0
  have he (i) (h₁ : a ≤ i) (h₂ : i≤b) :
      |block (fun d => g d*f d) 0 i - g i * F i| ≤ (g (a)-g i)*B := by
    induction i,h₁ using Nat.le_induction with
    | base =>
      have he : block (fun d => g d * f d) 0 a = g a * F a := by
        unfold F block
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by dsimp;rw [flat i (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2]
      simp [he]
    | succ i hi ih =>
      have ht := ha i hi h₂
      specialize ih (by omega)
      have hh := mul_le_mul_of_nonneg_left (hb i hi (by omega)) (sub_nonneg.mpr ht)
      have hc := abs_add_le (block (fun d => g d*f d) 0 i - g i * F i)
        ((g i-g (i+1))*F i)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)] at hc
      rw [block_step _ (by omega),show F (i+1)=F i+f (i+1) from block_step f (by omega),
        show block (fun d => g d*f d) 0 i + g (i+1)*f (i+1)-g (i+1)*(F i+f (i+1)) =
          block (fun d => g d*f d) 0 i - g i * F i + (g i-g (i+1))*F i by ring]
      exact hc.trans ((add_le_add ih hh).trans_eq (by ring))
  have hu := abs_sub_abs_le_abs_sub (block (fun d => g d*f d) 0 b) (g b*F b)
  have hh := mul_le_mul_of_nonneg_left (hb b h' le_rfl) (hg b h' le_rfl)
  rw [abs_mul,abs_of_nonneg (hg b h' le_rfl)] at hu
  unfold F at *
  linarith only [hu,he b h' le_rfl,hh]
theorem base_bound (ht : 0 < T)
    (hb : ∀ i, T ≤ i → i ≤ 5*T → |block f 0 i| ≤ B) :
    |block (fun d => W T (2*T^2) d*f d) 0 (5*T)| ≤ T*B := by
  have hh : W T (2*T^2) T = T := W_low ht (by nlinarith)
  conv_rhs => rw [← hh]
  apply flat_abel ht (by omega)
  · intro i hi hl
    rw [hh,W_low hi (by nlinarith)]
  · exact hb
  · intro i hi hl
    unfold W; positivity
  · exact fun i hi _ => W_anti (by omega) _ _

theorem interval_bound (ht : 0<T) (hn : 0 ≤ B)
    (hb : ∀ i, T ≤ i → i ≤ 5*T → |block f 0 i| ≤ B)
    (hl : 2*T^2 ≤ v) (hu : v < 5*T^2) :
    |block (fun d => piece T v d*f d) 0 (5*T)| ≤ 2*B/T := by
  let a := v/(2*T)
  let b := v/T
  have ha : T ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < 2*T)).mpr (by nlinarith)
  have hh : b ≤ 5*T := by
    unfold b
    by_contra! h
    have := (Nat.le_div_iff_mul_le ht).mp (show 5*T+1 ≤ v/T by omega)
    nlinarith
  have he : block (fun d => piece T v d*f d) 0 (5*T) = block (fun d => (1/(d:ℝ))*f d) a b := by
    have hsub : Ioc a b ⊆ Ioc 0 (5*T) := fun d h =>
      mem_Ioc.mpr ⟨by have := (mem_Ioc.mp h).1;omega,(mem_Ioc.mp h).2.trans hh⟩
    have hx (d) : (T*d ≤ v ∧ v < 2*T*d) ↔ d ∈ Ioc a b := by
      rw [mem_Ioc]
      unfold a b
      rw [Nat.div_lt_iff_lt_mul (by omega),Nat.le_div_iff_mul_le ht,mul_comm d,mul_comm d]
      tauto
    rw [block,block,← sum_subset hsub]
    · exact sum_congr rfl fun d hd => by rw [piece,if_pos ((hx d).mpr hd)]
    · exact fun d _ hd => by rw [piece,if_neg (mt (hx d).mp hd),zero_mul]
  rw [he]
  by_cases h : a < b
  · apply (abel (B:=2*B) h (by positivity) ?_ (fun _ _ _ => by positivity)
      (fun i hi _ => one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0< i))
        (by exact_mod_cast Nat.le_succ i))).trans
    · rw [one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast (by omega : T ≤ a+1))
    · intro i hi hu
      have he := block_split f (Nat.zero_le a) hi.le
      rw [show block f a i = block f 0 i-block f 0 a by linarith only [he]]
      apply (abs_sub _ _).trans
      rw [two_mul]
      exact add_le_add (hb i (by omega) (by omega)) (hb _ ha (by omega))
  rw [block,Ioc_eq_empty_of_le (le_of_not_gt h),sum_empty,abs_zero]
  positivity

end
end A262954.BoxSum
