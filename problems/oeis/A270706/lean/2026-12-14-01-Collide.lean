import Budget
namespace A270706.Smooth
open Finset Real
noncomputable section

def tauMax (X : ℕ) := (range (G X + 1)).sup fun n => n.divisors.card
def collision (q x y : ℕ) : ℝ := if G (1+y) ≡ G (1+x) [MOD q] then 1/(q:ℝ) else 0

lemma offdiag {X B : ℕ} (hb : 0 < B) {s : Finset ℕ} (hs : ∀ q ∈ s, B < q)
    {x y : ℕ} (_hx : x < X) (hy : y < X) (h : x < y) :
    ∑ q ∈ s, collision q x y ≤ (tauMax X:ℝ)/B := by
  have hg : G (1+x) < G (1+y) := by
    have hh := shift_strict (n := 0) (Nat.add_lt_add_left h 1)
    rw [shift,shift] at hh
    unfold G
    zify
    push_cast at hh
    linarith
  let t := G (1+y) - G (1+x)
  let u := s.filter fun q => G (1+y) ≡ G (1+x) [MOD q]
  have hu : u ⊆ t.divisors := by
    intro q hq
    have hd := (mem_filter.mp hq).2
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hg.le).mp hd.symm,by unfold t;omega⟩
  have ht : t ∈ range (G X+1) := mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.sub_le ..).trans (G_mono (show 1+y ≤ X by omega))))
  have hc : u.card ≤ tauMax X := (card_le_card hu).trans
    (le_sup (f := fun n => n.divisors.card) ht)
  rw [show ∑ q ∈ s, collision q x y = ∑ q ∈ u, 1/(q:ℝ) by simp [u,collision,sum_filter]]
  calc
    _ ≤ ∑ _q ∈ u, 1/(B:ℝ) := by
      apply sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hs q (mem_filter.mp hq).1).le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      gcongr

lemma collide_sum {X j B d : ℕ} (hb : 0 < B) (hd : 0 < d) (hj : j ≤ X)
    {s : Finset ℕ} (hs : s ⊆ Icc (B+1) d) :
    ∑ x ∈ range j, ∑ y ∈ range j, ∑ q ∈ s, collision q x y ≤
       X*(1+log d + X*((tauMax X:ℝ)/B)) := by
  have hs' : ∀ q ∈ s, B < q := fun _ hq => (mem_Icc.mp (hs hq)).1
  have hlog := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have hpair (x y : ℕ) (hx : x ∈ range j) (hy : y ∈ range j) :
      ∑ q ∈ s, collision q x y ≤
        (if x = y then 1+log d else 0) + (tauMax X:ℝ)/B := by
    have hx' := (mem_range.mp hx).trans_le hj
    have hy' := (mem_range.mp hy).trans_le hj
    split
    · rename_i h; subst y
      simp only [collision,Nat.ModEq.refl,if_true]
      exact (sum_recip (hs.trans (Icc_subset_Icc (by omega) le_rfl))).trans
        (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ (tauMax X:ℝ)/B))
    rename_i h
    rw [zero_add]
    rcases lt_or_gt_of_ne h with h|h
    · exact offdiag hb hs' hx' hy' h
    have he (q) : collision q x y = collision q y x := by
      simp only [collision,Nat.ModEq.comm (a := G (1+y)) (b := G (1+x))]
    simp_rw [he]
    exact offdiag hb hs' hy' hx' h
  calc
    _ ≤ ∑ x ∈ range j, ∑ y ∈ range j, ((if x=y then 1+log d else 0) + (tauMax X:ℝ)/B) :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hpair x y hx hy
    _ = j*(1+log d+j*((tauMax X:ℝ)/B)) := by
      simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq]
      rw [sum_congr rfl (fun x hx => if_pos hx : ∀ x ∈ range j, (if x ∈ range j then 1+log d else 0) = 1+log d),sum_const,card_range,nsmul_eq_mul,mul_add (j:ℝ)]
      ring
    _ ≤ _ := by gcongr


lemma energy_q {q d : ℕ} (hq : 0 < q) (hd : q ≤ d) (j Y : ℕ) :
    ∑ i ∈ nums q, ‖coeff 1 d j 1 Y ⟨q,i⟩‖^2 ≤
      4 * ∑ x ∈ range j, ∑ y ∈ range j, collision q x y := by
  have hq' : (0:ℝ) < q := by positivity
  have hc : |mainWeight 1 (d/q)| ≤ 2 := by
    obtain ⟨h1,h2⟩ := weight_interval (Nat.div_pos hd hq)
    rwa [abs_of_nonneg (by linarith)]
  calc
    _ ≤ ∑ i ∈ nums q, (2/(q:ℝ))^2 * ‖quarticSum j 1 1 q i‖^2 := by
      apply sum_le_sum
      intro i hi
      rw [←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (coeff_le hc i) 2
    _ ≤ ∑ i ∈ range q, (2/(q:ℝ))^2 * ‖quarticSum j 1 1 q i‖^2 := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      exact fun i hi => mem_range.mpr (mem_num.mp hi).1.2
    _ = _ := by
      rw [←mul_sum,quartic_energy hq,mul_sum,mul_sum,mul_sum]
      apply sum_congr rfl
      intro x hx
      simp only [one_mul,card_filter,Nat.cast_sum,mul_sum,collision]
      apply sum_congr rfl
      intro y hy
      split <;> push_cast <;> field_simp <;> ring

def budget (D X B : ℕ) : ℝ :=
  4 * (X*(1+log (6*D:ℝ) + X*((tauMax X:ℝ)/B)))

lemma budget_pos {D : ℕ} (hd : 0 < D) (X B : ℕ) : 0 ≤ budget D X B := by
  have h := log_nonneg (show (1:ℝ) ≤ 6*D by exact_mod_cast (show 1 ≤ 6*D by omega))
  unfold budget
  positivity

theorem energy {D d X B j : ℕ} (hd : d ∈ mid D) (hb : 0 < B) (hj : j ≤ X) (Y : ℕ) :
    ∑ w ∈ band 1 B d, ‖coeff 1 d j 1 Y w‖^2 ≤ budget D X B := by
  have hd' : d < 6*D := (mem_Ico.mp hd).2
  have hd0 : 0 < d := by have := (mem_Ico.mp hd).1;omega
  let s := (denoms 1 d).filter (B < ·)
  have hs : s ⊆ Icc (B+1) d := fun _ hq => mem_Icc.mpr
    ⟨(mem_filter.mp hq).2,(mem_den.mp (mem_filter.mp hq).1).1.2⟩
  rw [band,sum_sigma]
  apply (sum_le_sum (s := s) (fun q hq => energy_q (hb.trans (mem_filter.mp hq).2)
    (mem_Icc.mp (hs hq)).2 j Y)).trans
  rw [←mul_sum,sum_comm]
  simp_rw [sum_comm (s := s)]
  unfold budget
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (collide_sum hb hd0 hj hs).trans
  have hl : log d ≤ log (6*D:ℝ) := log_le_log (by positivity) (by exact_mod_cast hd'.le)
  gcongr

end
end A270706.Smooth
