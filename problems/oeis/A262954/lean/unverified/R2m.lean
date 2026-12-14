import R2l
open OMA.S_oeis_a262954
namespace A262954

namespace Arc
open Finset Local DivSum Wave
noncomputable section

theorem ram_bound (q u v : ℕ) : |(ram q u v).re| ≤ q := by
  apply le_trans (Complex.abs_re_le_norm _)
  apply le_trans (norm_sum_le ..)
  simp only [chord,psi,_root_.norm_mul,RCLike.norm_conj,e_norm,one_mul]
  have h : (red q).card ≤ q := (card_filter_le ..).trans_eq (card_range _)
  simpa using (show ((red q).card:ℝ) ≤ q by exact_mod_cast h)

theorem trace_abs (n q x : ℕ) : |trace n q x| ≤ 1 := by
  by_cases h : q=0
  · simp [trace,kernelL,h]
  rw [trace,abs_mul,kernelL,abs_div,Nat.abs_cast]
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_right (char_abs q) (by positivity))
    (ram_bound _ _ _) (abs_nonneg _) (by positivity))
  rw [div_mul_cancel₀ _ (by positivity)]

theorem trace_mean {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ x ∈ range q, trace n q x = (q:ℝ) * (b n q:ℝ) := by
  have ht := congrArg Complex.re (trace_full hq n)
  simp only [traceR,Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.intCast_re,
    Complex.natCast_im,zero_mul,sub_zero] at ht
  unfold trace
  rw [← mul_sum,ht,kernelL,char2,b]
  split
  · push_cast
    ring
  · simp

theorem trace_period {q : ℕ} (hq : 0 < q) (n x : ℕ) :
    ∑ t ∈ range q, trace n q (x+t) = (q:ℝ) * (b n q:ℝ) := by
  rw [← trace_mean hq n]
  let F (i : ℕ) := ram q (8*i^4) (8*n+1)
  have h : ∑ t ∈ range q, F (x+t) = ∑ t ∈ range q, F t := by
    simpa only [one_mul,add_comm _ x] using residue_perm hq (Nat.coprime_one_right q) x F
      (fun _ _ he => ram_congr ((he.pow 4).mul_left _) (.refl _))
  unfold trace
  rw [← mul_sum,← mul_sum,← Complex.re_sum,← Complex.re_sum]
  exact congrArg (fun z : ℂ => kernelL q * z.re) h

theorem trace_err {q : ℕ} (hq : 0 < q) (H n : ℕ) :
    |∑ x ∈ range H, trace n q x - (H:ℝ)*(b n q:ℝ)| ≤ 2*q := by
  have h (t) (ht : t ∈ range q) :
      |(∑ x ∈ range H, trace n q x) - ∑ x ∈ range H, trace n q (x+t)| ≤ 2*(q:ℝ) := by
    rw [abs_sub_comm]
    have hh := sum_range_add (trace n q) t H
    rw [add_comm, sum_range_add (trace n q) H t] at hh
    simp_rw [add_comm t] at hh
    have h₁ := abs_range (L:=t) (f:=fun i => trace n q (H+i)) (fun _ _ => trace_abs _ _ _)
    have h₂ := abs_range (L:=t) (f:=trace n q) (fun _ _ => trace_abs _ _ _)
    have ht' : (t:ℝ) < q := by exact_mod_cast mem_range.mp ht
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have hs := (abs_sum_le_sum_abs ..).trans (sum_le_sum h)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm (s := range q) (t := range H)] at hs
  simp_rw [trace_period hq n] at hs
  rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul,
    mul_left_comm (H:ℝ),← mul_sub,abs_mul,Nat.abs_cast] at hs
  exact le_of_mul_le_mul_left hs (by positivity)


theorem cut_small {H n x : ℕ} (hn : H^4 ≤ n) (hx : x < H) :
    H ≤ cut n x := by
  apply Nat.le_sqrt'.mpr
  have h : x+1 ≤ H := hx
  have hu : x^4 + H^2 ≤ H^4 := by
    have hv : (x^2+1) ≤ H^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (H^2) hv]
  omega

theorem segment_close {H n q D : ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (hq : 0 < q) (hd : (8*n).sqrt ≤ D) :
    |(∑ x ∈ range H, segment n q x) - (∑ x ∈ range H, trace n q x) * series D| ≤ 2*q := by
  rw [sum_mul,← sum_sub_distrib]
  apply le_trans (b := (H:ℝ) * (2*(q:ℝ)/H))
  · apply abs_range
    intro i hi
    rw [segment,← mul_sub,abs_mul,abs_sub_comm]
    have hd' : cut n i / q ≤ D := (Nat.div_le_self ..).trans
      ((Nat.sqrt_le_sqrt (by omega : 8*(n-i^4) ≤ 8*n)).trans hd)
    apply le_trans (mul_le_mul (trace_abs _ _ _) (series_diff hd') (abs_nonneg _) zero_le_one)
    rw [one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (H:ℝ) < q * (↑(cut n i / q:ℕ) + (1:ℝ)) := by
      exact_mod_cast (cut_small hn hi).trans_lt (Nat.lt_mul_div_succ _ hq)
    linarith
  · field_simp
    exact le_rfl

theorem segment_est {H n q D : ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (hq : 0 < q) (hd : (8*n).sqrt ≤ D) :
    |(∑ x ∈ range H, segment n q x) - (H:ℝ) * (b n q:ℝ) * series D| ≤ 6*q := by
  have h₁ := segment_close hn hH hq hd
  have h₂ := mul_le_mul (trace_err hq H n) (series_abs D) (abs_nonneg _) (by positivity)
  rw [← abs_mul,sub_mul] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem part_est {H n Y D : ℕ} {T : Finset ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (ht : T ⊆ Icc 1 Y) (hd : (8*n).sqrt ≤ D) :
    |part H n T - (H:ℝ) * (∑ q ∈ T, (b n q:ℝ)) * series D| ≤ 6*(Y:ℝ)^2 := by
  rw [part,mul_sum,sum_mul,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b := ∑ _q ∈ T, 6*(Y:ℝ))
  · apply sum_le_sum
    intro q hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ht hq)
    apply le_trans (segment_est hn hH hl hd)
    gcongr
  · rw [sum_const,nsmul_eq_mul,sq,mul_left_comm (T.card:ℝ)]
    have h : T.card ≤ Y := by simpa using card_le_card ht
    gcongr


theorem small_pos {H n E Y : ℕ} {T : Finset ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (ht : T ⊆ Icc 1 Y) (hb : (1:ℚ) ≤ E * ∑ q ∈ T, b n q)
    (hs : 32*E*Y^2 ≤ H) :
    (H:ℝ) ≤ 4*E*part H n T := by
  have hd : 1 ≤ (8*n).sqrt := by
    rw [Nat.le_sqrt']
    have : 0 < H^4 := by positivity
    omega
  have h₁ := (abs_le.mp (part_est hn hH ht (le_refl (8*n).sqrt))).1
  have h₂ := series_pos hd
  have h₃ : (1:ℝ) ≤ E * ∑ q ∈ T, (b n q:ℝ) := by exact_mod_cast hb
  have h₄ := mul_le_mul h₃ h₂ (by norm_num) (by linarith)
  have h₅ : 32*(E:ℝ)*Y^2 ≤ H := by exact_mod_cast hs
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) E),
    mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) H)]

theorem tail_bound {H n E Y D : ℕ} {T : Finset ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (ht : T ⊆ Icc 1 Y) (hb : (1:ℚ) ≤ E * ∑ q ∈ T, b n q)
    (hs : 32*E*Y^2 ≤ H) (hy : 1 ≤ Y) (hd : (8*n).sqrt ≤ D) (hf : ¬GoalAt n) :
    8*(E:ℝ)*part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  have h₀ : 0 < E := by by_contra! h; simp [show E=0 by omega] at hb; norm_num at hb
  have he : 32*E ≤ H := (Nat.le_mul_of_pos_right _ (pow_pos hy 2)).trans hs
  have hg : Y ≤ D := by
    have h₁ : Y^2 ≤ H := (Nat.le_mul_of_pos_left _ (by positivity)).trans hs
    apply le_trans _ hd
    rw [Nat.le_sqrt']
    have h₂ := Nat.le_self_pow (by decide : 4 ≠ 0) H
    omega
  have hq : part H n (Icc 1 D \ T) + part H n T = part H n (Icc 1 D) :=
    sum_sdiff (ht.trans (Icc_subset_Icc_right hg))
  have hp := part_bound hf hn hd
  have h₁ := small_pos hn hH ht hb hs
  have h₂ : 32*(E:ℝ) ≤ H := by exact_mod_cast he
  rw [← hq] at hp
  linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) E)]

theorem thin_tail (j : ℕ) :
    ∃ T : Finset ℕ, Icc 1 (Sift.cutoff j) ⊆ T ∧ T ⊆ Icc 1 ((Sift.cutoff j)^65260) ∧
      ∀ n H D : ℕ, H^4 ≤ n → 32*2^(120*j+1)*((Sift.cutoff j)^65260)^2 ≤ H →
        (8*n).sqrt ≤ D → ¬GoalAt n →
        8*(2:ℝ)^(120*j+1)*part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  obtain ⟨T,hT,ht,hb⟩ := short_positive j
  refine ⟨T,hT,ht,?_⟩
  intro n H D hn hs hd hf
  have hy : 1 ≤ (Sift.cutoff j)^65260 := Nat.one_le_pow _ _ (Sift.cutoff_le j).le
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hs
  have h := tail_bound (E := 2^(120*j+1)) hn hH ht (by push_cast; exact hb n) hs hy hd hf
  push_cast at h
  exact h

end
end Arc
end A262954
