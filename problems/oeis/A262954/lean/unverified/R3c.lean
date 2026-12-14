import R3b
open OMA.S_oeis_a262954
namespace A262954

namespace Centered
open Finset Sift Local Short DivSum Shift
noncomputable section

def keep (S : Finset ℕ) (n t : ℕ) :=
  {x ∈ S | (res n x).Coprime (res n (x+2*t))}

def paired (T S : Finset ℕ) (n t : ℕ) :=
  ∑ x ∈ keep S n t, rest T n x * rest T n (x+2*t)

theorem paired_sum (T S : Finset ℕ) (n H : ℕ) :
    (∑ i ∈ range H, paired T S n (i+1)) =
      ∑ x ∈ S, rest T n x * ∑ i ∈ free n (x+2) H (res n x), rest T n (x+2+2*i) := by
  unfold paired keep free
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show x+2*(i+1) = x+2+2*i by ring,mul_ite,mul_zero]

theorem row {n H x j : ℕ} {T : Finset ℕ}
    (h₁ : 1 ∈ T) (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : cutoff (j+17) ≤ H) (hn : (4*H)^4 ≤ n)
    (hn' : n < (4*((cutoff (j+17))^2)^498)^4)
    (hf : ¬GoalAt n) (hx : x ∈ screen n H (cutoff (j+17))) :
    (1 - low (res n x))*(H:ℤ) ≤
      2^(120*j+3) * (rest T n x * ∑ i ∈ free n (x+2) H (res n x),
        rest T n (x+2+2*i)) := by
  have hn₁ := (Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn
  have hl := low_le hf (screen_spec hn₁ hx).1
  have hu : (cutoff j)^65260 ≤ cutoff (j+17) :=
    (Nat.pow_le_pow_right (cutoff_le _).le (by decide : 65260 ≤ 70000)).trans inside
  have hv := first_one h₁ (fun d hd => mem_Icc.mpr
    ⟨(mem_Icc.mp (ht hd)).1,(mem_Icc.mp (ht hd)).2.trans hu⟩) hn₁ hx
  have he := mul_le_mul_of_nonneg_left (shift_free ht ht' hh hn hn' hf hx) (sub_nonneg.mpr hl)
  rw [show rest T n x = low (res n x) - 1 by rw [rest,hv]]
  linarith only [he]


theorem paired_total {n H j : ℕ} {T S : Finset ℕ}
    (h₁ : 1 ∈ T) (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : cutoff (j+17) ≤ H) (hn : (4*H)^4 ≤ n)
    (hn' : n < (4*((cutoff (j+17))^2)^498)^4)
    (hf : ¬GoalAt n) (hs : S ⊆ screen n H (cutoff (j+17))) :
    ((S.card:ℤ)-1)*H ≤ 2^(120*j+3) * ∑ i ∈ range H, paired T S n (i+1) := by
  have hn₁ := (Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn
  have hv := low_total hf (S:=S) fun _ hx => (screen_spec hn₁ (hs hx)).1
  rw [paired_sum,mul_sum]
  apply le_trans _ (sum_le_sum fun x hx => row h₁ ht ht' hh hn hn' hf (hs hx))
  rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hv _) (Int.natCast_nonneg _)


theorem some_shift {n H j : ℕ} {T S : Finset ℕ}
    (h₁ : 1 ∈ T) (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : cutoff (j+17) ≤ H) (hn : (4*H)^4 ≤ n)
    (hn' : n < (4*((cutoff (j+17))^2)^498)^4)
    (hf : ¬GoalAt n) (hs : S ⊆ screen n H (cutoff (j+17))) :
    ∃ t ∈ Icc 1 H, (S.card:ℤ)-1 ≤ 2^(120*j+3) * paired T S n t := by
  have hv := paired_total h₁ ht ht' hh hn hn' hf hs
  have hh' : 0 < H := (cutoff_le _).le.trans hh
  have he : (∑ _i ∈ range H, ((S.card:ℤ)-1)) ≤ ∑ i ∈ range H,
      (2:ℤ)^(120*j+3)*paired T S n (i+1) := by
    rwa [sum_const,nsmul_eq_mul,card_range,mul_comm,← mul_sum]
  obtain ⟨i,hi,h⟩ := exists_le_of_sum_le (show (range H).Nonempty from ⟨0,mem_range.mpr hh'⟩) he
  exact ⟨i+1,mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩,h⟩


theorem sieve_card {H j : ℕ} (hh : (cutoff (j+17))^498 ≤ H) (n : ℕ) :
    (H:ℤ) ≤ 2^(120*j+2042)*((screen n H (cutoff (j+17))).card-1:ℤ) := by
  have hw := (Nat.le_self_pow (by decide : 498 ≠ 0) (cutoff (j+17))).trans hh
  have hs : 2^(120*j+2042) ≤ H := by
    rw [show 120*j+2042 = 120*(j+17)+2 by omega]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 120*(j+17)+2 ≤ 120*(j+17)+20)).trans ((scale_ge (by omega)).trans hw)
  have he := many_rough n (j+17) hh
  rw [← screen_card,← pow_succ',show 120*(j+17)+1=120*j+2041 by omega] at he
  have ht : (H:ℤ) ≤ 2^(120*j+2041)*((screen n H (cutoff (j+17))).card:ℤ) :=
    by exact_mod_cast he
  have hu : (2:ℤ)^(120*j+2042) ≤ H := by exact_mod_cast hs
  rw [pow_succ (2:ℤ) (120*j+2041)] at hu ⊢
  linarith only [ht,hu]


theorem strong_shift (j : ℕ) :
    ∃ T : Finset ℕ, Icc 1 (cutoff j) ⊆ T ∧ T ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ {n H : ℕ}, (cutoff (j+17))^498 ≤ H → (4*H)^4 ≤ n →
      n < (4*((cutoff (j+17))^2)^498)^4 → ¬GoalAt n →
      ∃ t ∈ Icc 1 H, (H:ℤ) ≤ 2^(240*j+2045)*paired T (screen n H (cutoff (j+17))) n t := by
  obtain ⟨T,h₁,ht,ht'⟩ := selected j
  refine ⟨T,h₁,ht,?_⟩
  intro n H hh hn hn' hf
  have hw := (Nat.le_self_pow (by decide : 498 ≠ 0) (cutoff (j+17))).trans hh
  obtain ⟨t,ht₁,he⟩ := some_shift (h₁ (mem_Icc.mpr ⟨le_rfl,(cutoff_le j).le⟩))
    ht (ht' n) hw hn hn' hf Subset.rfl
  refine ⟨t,ht₁,(sieve_card hh n).trans ?_⟩
  rw [show 240*j+2045=120*j+2042+(120*j+3) by omega,pow_add _ (120*j+2042) (120*j+3),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg (by decide : (0:ℤ) ≤ 2) (120*j+2042))

theorem rest_sum {T : Finset ℕ} {n x : ℕ} (ht : T ⊆ Icc 1 (bound n)) (hx : x^4 < n) :
    rest T n x = ∑ d ∈ Icc 1 (bound n) \ T, value n x d := by
  rw [rest,first,low_expansion hx,sub_eq_iff_eq_add,sum_sdiff ht]
  rfl


theorem keep_eq (n H W t : ℕ) :
    keep (screen n H W) n t = clean n H W (2*t) := rfl

theorem expansion {n H t : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 (bound n)) (hn : (2*H+2*t)^4 ≤ n) (W : ℕ) :
    paired T (screen n H W) n t =
      ∑ d ∈ Icc 1 (bound n) \ T, ∑ e ∈ Icc 1 (bound n) \ T with d.Coprime e,
        bias d * bias e * (joint n (2*t) d e (clean n H W (2*t))).card := by
  let S := clean n H W (2*t)
  have he (x : ℕ) (hx : x ∈ S) :
      rest T n x * rest T n (x+2*t) =
        ∑ d ∈ Icc 1 (bound n) \ T, ∑ e ∈ Icc 1 (bound n) \ T,
          value n x d * value n (x+2*t) e := by
    have hv : (x+2*t)^4 < n := (Nat.pow_lt_pow_left (Nat.add_lt_add_right
      (screen_lt (mem_filter.mp hx).1) (2*t)) (by decide : 4 ≠ 0)).trans_le hn
    have hl := (Nat.pow_le_pow_left (Nat.le_add_right x (2*t)) 4).trans_lt hv
    rw [rest_sum ht hl,rest_sum ht hv,sum_mul]
    simp_rw [mul_sum]
  rw [paired,keep_eq,sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [joint_sum]
  split
  · rfl
  · rename_i hc
    have hz : joint n (2*t) d e S = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hm => hc (joint_coprime hn hm)
    simp [hz]

end
end Centered

end A262954
