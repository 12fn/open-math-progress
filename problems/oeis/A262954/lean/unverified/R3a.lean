import salvage
open OMA.S_oeis_a262954
namespace A262954

namespace Centered
open Finset Sift Local Short DivSum Shift
noncomputable section

def first (T : Finset ℕ) (n x : ℕ) := ∑ d ∈ T, value n x d

def rest (T : Finset ℕ) (n x : ℕ) := low (res n x) - first T n x

theorem count_class {a H d r : ℕ} (ho : d%2=1) (hr : r < d) :
    |(#{i ∈ range H | (a+2*i)%d = r}:ℚ) - H/(d:ℚ)| ≤ 1 := by
  obtain ⟨j,hj,he⟩ := index_residue (a:=a)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)) hr
  have h₁ := filter_class (f:=blocked 0) (S:=∅) (a:=a) (m:=2) (H:=H) hj
  simp only [he]
  simp [survivors] at h₁
  rw [h₁]
  exact len_error (by omega)

theorem count_block {a H d n : ℕ} (ho : d%2=1) :
    |(#{i ∈ range H | (a+2*i)%d ∈ blocked n d}:ℚ) -
      (blocked n d).card * ((H:ℚ)/d)| ≤ (blocked n d).card := by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  let C (r : ℕ) : ℚ := #{i ∈ range H | (a+2*i)%d = r}
  have he : |∑ r ∈ blocked n d, (C r - H/(d:ℚ))| ≤ ∑ _r ∈ blocked n d, (1:ℚ) :=
    le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ hr =>
      count_class ho (mem_range.mp (mem_filter.mp hr).1))
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at he
  exact he


theorem value_residue {n x d : ℕ} (hd : 0 < d) (hl : 8*x^4+d^2 ≤ 8*n) :
    value n x d = if x%d ∈ blocked n d then bias d else 0 := by
  have hm : x%d ≡ x [MOD d] := Nat.mod_mod ..
  have he : x%d ∈ blocked n d ↔ 8*x^4 ≡ 8*n+1 [MOD d] :=
    ⟨fun h => ((hm.pow 4).mul_left 8).symm.trans (mem_filter.mp h).2,blocked_of_mod hd⟩
  simp only [value,he,and_iff_right (show d^2 < res n x by unfold res; omega)]

theorem value_total {n a H d : ℕ} (hd : 0 < d)
    (hl : ∀ i < H, 8*(a+2*i)^4 + d^2 ≤ 8*n) :
    (∑ i ∈ range H, value n (a+2*i) d) =
      bias d * #{i ∈ range H | (a+2*i)%d ∈ blocked n d} := by
  rw [sum_congr rfl (fun _ hi => value_residue hd (hl _ (mem_range.mp hi))),
    ← sum_filter,sum_const,nsmul_eq_mul,mul_comm]


theorem value_error {n a H d : ℕ} (hd : 0 < d)
    (hl : ∀ i < H, 8*(a+2*i)^4 + d^2 ≤ 8*n) :
    |((∑ i ∈ range H, value n (a+2*i) d:ℤ):ℚ) - H*center n d| ≤
      ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ) := by
  rw [value_total hd hl, Int.cast_mul,Int.cast_natCast]
  unfold center
  by_cases ho : d%2=1
  · rw [if_pos ho,show (H:ℚ)*((bias d:ℚ)*(blocked n d).card/d) =
        (bias d:ℚ) * ((blocked n d).card * ((H:ℚ)/d)) by ring,
      ← mul_sub,abs_mul]
    have hb : |(bias d:ℚ)| ≤ 1 := by unfold bias; split_ifs <;> norm_num
    exact (mul_le_mul hb (count_block ho) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have he : bias d = 0 := by unfold bias; split_ifs <;> omega
    simp [he,ho]

theorem first_error {j R n a H : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 R)
    (hr : R ≤ cutoff j) (hl : ∀ i < H, 8*(a+2*i)^4 + R^2 ≤ 8*n) :
    |((∑ i ∈ range H, first T n (a+2*i):ℤ):ℚ) - H*(∑ d ∈ T, center n d)| ≤
      R * 2^(240*j) := by
  unfold first
  rw [sum_comm,Int.cast_sum,mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (roots_uniform (n:=n) ht hr)
  exact sum_le_sum fun d hd => value_error (mem_Icc.mp (ht hd)).1 (fun i hi =>
    le_trans (Nat.add_le_add_left (Nat.pow_le_pow_left (mem_Icc.mp (ht hd)).2 2) _) (hl i hi))


theorem low_le {n x : ℕ} (hf : ¬GoalAt n) (hx : eligible n x) :
    low (res n x) ≤ 1 := by
  simpa using low_total (S:={x}) hf (by simpa using hx)

theorem first_abs {T : Finset ℕ} {R : ℕ} (ht : T ⊆ Icc 1 R) (n x : ℕ) :
    |first T n x| ≤ (R:ℤ) := by
  have hh : T.card ≤ R := (card_le_card ht).trans (by simp)
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b:=∑ _d ∈ T, (1:ℤ))
  · exact sum_le_sum fun d _ => by unfold value bias; split_ifs <;> norm_num
  · simpa using hh

theorem first_one {T : Finset ℕ} {n H W x : ℕ} (h₁ : 1 ∈ T) (ht : T ⊆ Icc 1 W)
    (hn : (2*H)^4 ≤ n) (hx : x ∈ screen n H W) : first T n x = 1 := by
  obtain ⟨⟨hl,_⟩,hg⟩ := screen_spec hn hx
  rw [first,sum_eq_single_of_mem 1 h₁]
  · rw [value,if_pos ⟨by unfold res; omega,by unfold Nat.ModEq; omega⟩]
    decide
  · intro d hd hne
    obtain ⟨hp,hq⟩ := mem_Icc.mp (ht hd)
    obtain ⟨p,hpr,hpd⟩ := Nat.exists_prime_and_dvd hne
    rw [value,if_neg]
    intro h
    have he : d ∣ res n x := by
      rw [show res n x = 8*n+1-8*x^4 by unfold res; omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp h.2
    exact (hg p hpr (hpd.trans he)).not_ge ((Nat.le_of_dvd hp hpd).trans hq)


theorem shifted_eligible {n H W x i : ℕ} (hn : (4*H)^4 ≤ n)
    (hx : x ∈ screen n H W) (hi : i < H) : eligible n (x+2+2*i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hj' := mem_range.mp (mem_filter.mp hj).1
  rw [show phase n+2*j+2+2*i = phase n+2*(j+1+i) by ring]
  exact phase_spec (H:=2*H) (by rw [show 2*(2*H)=4*H by ring]; exact hn) (by omega)

theorem low_progression {a n H : ℕ} (hf : ¬GoalAt n)
    (hs : ∀ i < H, eligible n (a+2*i)) :
    (∑ i ∈ range H, low (res n (a+2*i))) ≤ 1 := by
  have hh := low_total hf (S:=(range H).image (fun i => a+2*i)) (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact hs i (mem_range.mp hi))
  rwa [sum_image (by intro x _ y _ he; dsimp at he; omega)] at hh

theorem rest_progression {n a H j : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : (cutoff j)^70000 ≤ H)
    (hl : ∀ i < H, 8*(a+2*i)^4 + ((cutoff j)^65260)^2 ≤ 8*n)
    (hs : ∀ i < H, eligible n (a+2*i)) (hf : ¬GoalAt n) :
    (2:ℤ)^(120*j+2) * ∑ i ∈ range H, rest T n (a+2*i) ≤ -(H:ℤ) := by
  have hm := (abs_le.mp (first_error ht (cut_sixteen j) hl)).1
  have hv : ((∑ i ∈ range H, low (res n (a+2*i)):ℤ):ℚ) ≤ 1 :=
    by exact_mod_cast low_progression hf hs
  have hw : ((∑ i ∈ range H, rest T n (a+2*i):ℤ):ℚ) ≤ 1 +
      (↑((cutoff j)^65260:ℕ):ℚ)*2^(240*(j+16)) - H*(∑ d ∈ T, center n d) := by
    unfold rest
    rw [sum_sub_distrib,Int.cast_sub]
    linarith only [hm,hv]
  have hp : (1:ℚ) ≤ ↑((cutoff j)^65260:ℕ) := by
    exact_mod_cast Nat.one_le_pow 65260 _ (cutoff_le j).le
  have hq := omitted_alg (i:=120*j+1) (k:=240*(j+16)) hp (by
    rw [show 240*(j+16)+(120*j+1)+2 = 240*(j+16)+120*j+3 by omega,Nat.cast_pow]
    exact exp_fit hh) ht' hw
  exact_mod_cast hq


theorem rest_abs {T : Finset ℕ} {R n x : ℕ} (ht : T ⊆ Icc 1 R)
    (hf : ¬GoalAt n) (hx : eligible n x) : |rest T n x| ≤ (R:ℤ)+1 := by
  unfold rest
  rw [abs_le]
  have := low_nonneg n x
  have := low_le hf hx
  have := abs_le.mp (first_abs ht n x)
  omega

theorem visit {a H p n W : ℕ} (hp : p.Prime) (hw : 1 < W) (hl : W < p)
    (hs : ∀ i < H, eligible n (a+2*i)) :
    #{i ∈ range H | p ∣ res n (a+2*i)} ≤ 4*(H/W+1) := by
  have h₂ : p ≠ 2 := by omega
  have ho := hp.eq_two_or_odd.resolve_left h₂
  have hc : {i ∈ range H | p ∣ res n (a+2*i)} ⊆
      {i ∈ range H | (a+2*i)%p ∈ blocked n p} := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,blocked_of_mod hp.pos
      (congr_res (hs i (mem_range.mp hi)).1 h)⟩
  apply (card_le_card hc).trans
  rw [← sum_card_fiberwise_eq_card_filter]
  apply le_trans (b:=∑ _r ∈ blocked n p, (H/W+1))
  · apply sum_le_sum
    intro r hr
    obtain ⟨j,hj,he⟩ := index_residue (a:=a)
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)) (mem_range.mp (mem_filter.mp hr).1)
    simp only [he]
    apply class_size hp.pos
    · intro i hi
      exact (mem_range.mp (mem_filter.mp hi).1).trans
        ((Nat.lt_mul_div_succ _ (show 0 < W by omega)).trans_le (Nat.mul_le_mul_right _ hl.le))
    · intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (block_valid hp h₂).2.1

end
end Centered
end A262954
