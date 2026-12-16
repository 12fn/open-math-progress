import Temper
namespace A270706.Independent
open Finset Real Filter A270706.Interval A270706.Selective A270706.Refine
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def dec (p : ℕ) : ℝ := 1/((p:ℝ)-1)-1/p
lemma dec_nonneg {p : ℕ} (hp : 7 ≤ p) : 0 ≤ dec p := by
  have h : (7:ℝ) ≤ p := by exact_mod_cast hp
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma dec_total {b : ℕ} (hb : 7 ≤ b) : ∑ p ∈ small b, dec p ≤ 1/6 := by
  have he : ∑ p ∈ Icc 7 b, dec p = 1/6-1/(b:ℝ) := by
    induction b,hb using Nat.le_induction with
    | base => norm_num [dec]
    | succ b hb ih =>
      rw [sum_Icc_succ_top (by omega),ih]
      unfold dec;push_cast;ring_nf
  have hs : small b ⊆ Icc 7 b := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := small_spec.mp hp
    exact mem_Icc.mpr ⟨by have := h2.2;omega,h1⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => dec_nonneg (mem_Icc.mp hp).1)).trans
  rw [he]
  exact sub_le_self _ (by positivity)

lemma local_d {p t : ℝ} (hp : 7 ≤ p) (ht : 0 ≤ t) (h : t*p ≤ 4) :
    -log (1-t) ≤ 4/p + 32*(1/(p-1)-1/p) := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < 1-t := by nlinarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hh
  apply hh.trans
  apply le_trans (b := 4/(p-4))
  · have h2 : 0 < p-4 := by linarith
    field_simp
    nlinarith
  have h2 : 0 < p-4 := by linarith
  have h3 : 0 < p-1 := by linarith
  field_simp
  nlinarith

lemma mass_d {l : ℝ} (hl : 0 < l) {b : ℕ} (hb : 7 ≤ b) (n : ℕ) :
    -log (density n (small b)) ≤
      2*log (level l b) + 8*log b/l + 32/6 := by
  have hs : small b ⊆ headSet b := fun p hp =>
    head_iff.mpr ⟨(small_spec.mp hp).1,(small_spec.mp hp).2.1⟩
  have h1 := sum_prime_logs (by omega : 1 ≤ b) (s:=small b)
    (fun p hp => ⟨(small_spec.mp hp).2.1.1,(small_spec.mp hp).1⟩)
  have h2 := log_w hl (head_inert b)
  have hw : 2*∑ p ∈ small b, w l p ≤ log (level l b) :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => w_nn ..))
      (by norm_num : (0:ℝ) ≤ 2)).trans h2
  have h3 (p : ℕ) (hp : p ∈ small b) :
      0 < 1-((rootsAt n p).card:ℝ)/p := by
    simpa [density] using density_pos (s := {p})
      (by simpa [admissible] using small_admissible b p hp) n
  rw [density,Real.log_prod (fun p hp => (h3 p hp).ne'),←sum_neg_distrib]
  apply le_trans (b := ∑ p ∈ small b, (4*w l p + 4*(log p/p/l) + 32*dec p))
  · apply sum_le_sum
    intro p hp
    obtain ⟨_,hi,h5⟩ := small_spec.mp hp
    have h7 : (7:ℝ) ≤ p := by exact_mod_cast (by have := hi.2;omega : 7 ≤ p)
    apply (local_d h7 (by positivity) (by
      rw [div_mul_cancel₀ _ (by positivity)]
      exact_mod_cast roots_bound hi.1 h5.le)).trans
    unfold dec
    rw [show (4:ℝ)/p = 4*(1/p) by ring]
    linarith [temp hi.1.pos hl]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←sum_div]
  rw [mul_div_assoc (8:ℝ)]
  have hs1 := div_le_div_of_nonneg_right h1 hl.le
  rw [mul_div_assoc (2:ℝ)] at hs1
  linarith [dec_total hb,hs1]


lemma density_uniform {H b : ℕ} (ht : 10000 ≤ H) (h : Refine.Good H b) (n : ℕ) :
    1 ≤ 729*(L H)^2*density n (small b) := by
  have h8 := L8 ht
  have hl : 0 < L H := by linarith
  rcases h with ⟨_,rfl⟩|⟨h50,hb,_,hlog,_⟩
  · have he : small 0 = ∅ := by ext;simp [small_spec];omega
    simp only [density,he,prod_empty,mul_one]
    nlinarith
  have h1 : -log (density n (small b)) ≤ 6+2*log (L H) := by
    have hr := Real.log_le_log (level_pos hl b)
      ((level_upper hl b).trans (by linarith : (1+L H/2)*100/99 ≤ L H))
    linarith [mass_d hl hb n,(div_le_iff₀ hl).mpr
      (by linarith : 8*log b ≤ (16/25)*L H)]
  have h2 := Real.exp_le_exp.mpr h1
  have hp := density_pos (small_admissible b) n
  rw [Real.exp_neg,Real.exp_log hp,exp_add,show (2:ℝ)=↑(2:ℕ) by norm_num,
    exp_nat_mul,exp_log hl,inv_le_iff_one_le_mul₀ hp] at h2
  have h3 : exp 6 ≤ 729 := by
    rw [show (6:ℝ)=↑(6:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le _).trans (by norm_num)
  apply h2.trans
  gcongr


open Grid (track)

def kept (n H b a : ℕ) :=
  (track n H b a).filter fun i => Selective.mark n H b i < 6

lemma retain {H b : ℕ} (ht : 10000 ≤ H) (good : Refine.Good H b) (n a : ℕ) :
    (track n H b a).card ≤ 600*(kept n H b a).card := by
  let s := track n H b a
  let f := fun i => Selective.mark n H b i < 6
  let bad := s.filter fun i => ¬f i
  have hi : 6*(bad.card:ℝ) ≤ (599/100)*s.card := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    apply le_trans _ (Refine.mark_total ht good n a)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => ¬f i) s)
      (fun _ _ _ => Selective.mark_pos ..))
    exact sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
  have h2 : ((s.filter f).card:ℝ) + bad.card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not f
  exact_mod_cast (show (s.card:ℝ) ≤ 600*(s.filter f).card by linarith)

lemma kept_size {H b : ℕ} (ht : 10000 ≤ H) (h : Refine.Good H b) (n a : ℕ) :
    (H:ℝ) ≤ 450000*(L H)^2*(kept n H b a).card := by
  have h1 := (lower_mass ht h n a).2
  rw [Grid.measure,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num)] at h1
  have h2 : ((track n H b a).card:ℝ) ≤ 600*(kept n H b a).card :=
    by exact_mod_cast retain ht h n a
  have h3 := mul_le_mul_of_nonneg_left (density_uniform ht h n) (Nat.cast_nonneg (α:=ℝ) H)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg (L H))
  linarith [mul_nonneg (sq_nonneg (L H)) (Nat.cast_nonneg (α:=ℝ) (kept n H b a).card)]

end
end A270706.Independent
