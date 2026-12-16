import Amplify
namespace A270706.Fine
open Finset Real
open A270706.Moment (avg cycles avg_crt avg_abs avg_mul avg_const avg_dvd zero_pp coeff_cycle
  box mem_box coprime_unique simple simple_cycle sum_periods)
noncomputable section

def push (B : ℕ) := (B:ℝ)^(12/25:ℝ)
def edge (H : ℕ) := (H:ℝ)^(1/50:ℝ)

lemma push_lower {q B : ℕ} (hq : B ≤ q) (hb : 0 < B) (h : ¬thin q) :
    push B ≤ boost q := by
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hb.trans_le hq
  unfold push boost
  apply le_trans _ (Real.rpow_le_rpow (by positivity) (le_of_not_gt h)
    (by norm_num : (0:ℝ) ≤ 49/100))
  rw [←Real.rpow_mul (by positivity)]
  exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) (by norm_num :
    (0:ℝ) ≤ 12/25)).trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))

def edgeBound (C : ℝ) := ∀ n q : ℕ, 0 < q → ¬thin q →
    |coeffMean n q| * q ≤ C*edge q

lemma edge_exists : ∃ C : ℝ, 0 < C ∧ edgeBound C := by
  obtain ⟨C,hC,hc⟩ := abundance (by norm_num : (1:ℝ) ≤ 16)
    (by norm_num : (0:ℝ)<1/100)
  refine ⟨C,by linarith,fun n q hq ht => ?_⟩
  have hh := (mul_le_mul_of_nonneg_left (le_of_not_gt ht) (abs_nonneg (coeffMean n q))).trans
    ((rad_weight n hq).trans (hc _ hq))
  have h1 := mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ (q:ℝ)^(1/100:ℝ))
  rw [mul_assoc,mul_assoc C,←Real.rpow_add (by positivity),←Real.rpow_add (by positivity),
      show (99/100:ℝ)+1/100=1 by norm_num,show (1/100:ℝ)+1/100=1/50 by norm_num,
      Real.rpow_one] at h1
  exact h1

lemma simple_ave {s B m : ℕ} {u : Fin s → ℕ} (hb : 0 < B)
    (hu : ∀ i, B ≤ u i) (ht : ∀ i, ¬thin (u i)) :
    push B ^ s * |avg m (simple u)| ≤ |avg m (tensor u)| := by
  have he : tensor u = fun n => (∏ i, boost (u i)) * simple u n := by
    funext n
    simp [tensor,simple,raised,prod_mul_distrib]
  have hn : 0 ≤ ∏ i, boost (u i) := prod_nonneg fun _ _ => boost_nonneg _
  rw [he,avg_mul,abs_mul,abs_of_nonneg hn]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h : ∏ _i : Fin s, push B ≤ ∏ i, boost (u i) := by
    apply prod_le_prod (fun _ _ => by unfold push; positivity)
    intro i _
    exact push_lower (hu i) hb (ht i)
  simpa using h

lemma partial_period {q : ℕ} {f : ℕ → ℝ} {L : ℝ} (hq : 0 < q) (hc : cycles q f)
    (hb : ∀ n, |f n| * q ≤ L) (N : ℕ) :
    |∑ n ∈ range N, f n| ≤ N*|avg q f| + L := by
  conv_lhs => arg 1; lhs; arg 1; rw [←Nat.div_add_mod N q]
  rw [sum_range_add,sum_periods hc]
  apply (abs_add_le ..).trans
  apply add_le_add
  · have he : (∑ n ∈ range q, f n) = q*avg q f := by
      rw [avg,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    rw [he,←mul_assoc,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N q) (abs_nonneg _)
  · apply (abs_sum_le_sum_abs ..).trans
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<q)
    rw [sum_mul]
    apply le_trans (sum_le_sum (s := range (N%q)) fun i _ => hb (q*(N/q)+i))
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm L]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N hq).le)
      ((by positivity : 0 ≤ |f 0| * (q:ℝ)).trans (hb 0))

lemma simple_sum {s H m : ℕ} {u : Fin s → ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C)
    (hm : 0 < m) (hu : u ∈ box s m) (hH : ∀ i, u i ≤ H) (ht : ∀ i, ¬thin (u i)) (N : ℕ) :
    |∑ n ∈ range N, simple u n| ≤ N*|avg m (simple u)| + (C*edge H)^s := by
  let q := ∏ i, u i
  have hi (i) := Nat.pos_of_mem_divisors (mem_box.mp hu i)
  have hq : 0 < q := prod_pos (fun i _ => hi i)
  have hp : u ∈ box s q := mem_box.mpr fun i =>
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem _ (mem_univ i),hq.ne'⟩
  have hc : cycles q (simple u) := simple_cycle hp
  have hd : avg m (simple u) = avg q (simple u) :=
    (avg_dvd (simple_cycle hu) (Nat.mul_pos hm hq) (dvd_mul_right ..)).symm.trans
      (avg_dvd hc (Nat.mul_pos hm hq) (dvd_mul_left ..))
  rw [hd]
  refine partial_period hq hc ?_ N
  intro n
  rw [simple,Finset.abs_prod,show q = _ from rfl,Nat.cast_prod,←prod_mul_distrib]
  have h (i) : |coeffMean n (u i)| * u i ≤ C*edge H := by
    apply (hE _ _ (hi i) (ht i)).trans
    unfold edge
    gcongr
    exact hH i
  simpa using (prod_le_prod (s := univ) (fun i _ => by positivity)
    (fun i _ => h i))

end
end A270706.Fine
