import Rows
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

def coef (R d : ℕ) := if d ∣ R then char2 d else 0

theorem W_div (hd : d ∣ R) (hR : 0<R) (T : ℕ) :
    W T R d = (↑(min (R/d) (2*T) - T:ℕ):ℝ) := by
  have hp := Nat.pos_of_dvd_of_pos hd hR
  have he : min R (2*T*d) - T*d = (min (R/d) (2*T)-T)*d := by
    rw [Nat.sub_mul,show min (R/d) (2*T)*d = min (R/d*d) (2*T*d) by
      rcases le_total (R/d) (2*T) with h|h
      · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_right _ h)]
      · rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_right _ h)],Nat.div_mul_cancel hd]
  rw [W,he,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]

theorem W_count (hd : d ∣ R) (hR : 0<R) (T : ℕ) :
    (∑ t ∈ Ico T (2*T), if R/d ≤ t then (1:ℝ) else 0) + W T R d = T := by
  rw [W_div hd hR,← sum_filter,show {t ∈ Ico T (2*T) | R/d ≤ t} =
    Ico (max T (R/d)) (2*T) by ext;simp,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  exact_mod_cast (by omega : 2*T - max T (R/d) + (min (R/d) (2*T)-T)=T)

theorem W_support (ht : 0<T) (hu : R ≤ 5*T^2) (hd : 5*T < d) :
    W T R d = 0 :=
  W_high (by nlinarith)

theorem sum_on (h : 0<R) (g : ℕ → ℝ) (h₀ : ∀ d, X < d → g d=0) :
    block (fun d => g d * coef R d) 0 X = ∑ d ∈ R.divisors,g d * char2 d := by
  have he : {d ∈ Ioc 0 X | d ∣ R}=R.divisors.filter (fun d => d≤X) := by
    ext d
    rw [mem_filter,mem_filter,Nat.mem_divisors,mem_Ioc]
    exact ⟨fun ⟨⟨_,hl⟩,hd⟩ => ⟨⟨hd,h.ne'⟩,hl⟩,fun ⟨⟨hd,_⟩,hl⟩ =>
      ⟨⟨Nat.pos_of_dvd_of_pos hd h,hl⟩,hd⟩⟩
  unfold block coef
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,he]
  apply sum_subset (filter_subset ..)
  intro d hd hh
  rw [h₀ d (lt_of_not_ge (fun hl => hh (mem_filter.mpr ⟨hd,hl⟩))),zero_mul]

theorem left_row (h : 0<R) (t : ℕ) :
    block (coef R) 0 t = ∑ d ∈ R.divisors, (if d ≤ t then (1:ℝ) else 0)*char2 d := by
  rw [← sum_on (X:=t) h _ (fun d hd => if_neg hd.not_ge)]
  exact sum_congr rfl fun d hd => by dsimp;rw [if_pos (mem_Ioc.mp hd).2,one_mul]

theorem complementary (hm : R%8=1) (t : ℕ) :
    block (coef R) 0 t = ∑ d ∈ R.divisors,(if R/d ≤ t then (1:ℝ) else 0)*char2 d := by
  have h : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,h.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 h.ne'
  rw [left_row h]
  symm
  refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
  intro d hd
  rw [char_complement hm (Nat.mem_divisors.mp hd).1]

theorem combined (hm : R%8=1) (ht : 0<T) (hu : R ≤ 5*T^2) :
    (∑ t ∈ Ico T (2*T),block (coef R) 0 t) +
    block (fun d => W T R d * coef R d) 0 (5*T) = (T:ℝ)*sigma 2 R := by
  have h : 0<R := by omega
  have he : (sigma 2 R:ℝ) = ∑ d ∈ R.divisors,char2 d := by
    rw [sigma,Int.cast_sum]
    exact sum_congr rfl fun d hd => by
      rw [char2,if_pos (odd_dvd (by omega : R%2=1) (Nat.mem_divisors.mp hd).1)]
  simp_rw [complementary hm]
  rw [sum_on h _ (fun d hd => W_support ht hu hd),sum_comm,← sum_add_distrib,he,mul_sum]
  exact sum_congr rfl fun d hd => by
    rw [← sum_mul,← add_mul,W_count (Nat.mem_divisors.mp hd).1 h]
end
end A262954.BoxSum
