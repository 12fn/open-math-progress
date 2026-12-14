import Apply
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


def raw (n L q : ℕ) := ∑ x ∈ range L, trace n q x
def sumQ (n L X : ℕ) (J : Finset ℕ) := ∑ q ∈ J, raw n L q * series (X/q)
def center (n T : ℕ) (J : Finset ℕ) := (∑ q ∈ J, (Local.b n q:ℝ)) * series (5*T)

theorem unfold_row (hx : x^4 ≤ n) (X : ℕ) :
    block (coef (res n x)) 0 X = ∑ q ∈ Icc 1 X,trace n q x * series (X/q) := by
  have he := hyp_sum X (fun q k => trace n q x * kernelL k)
  simp_rw [← mul_sum] at he
  unfold series block
  rw [← he,show Ioc 0 X=Icc 1 X by ext; simp; omega]
  refine sum_congr rfl fun d hd => ?_
  rw [expand_div (mem_Icc.mp hd).1]
  simp only [Nat.modEq_iff_dvd' (show 8*x^4 ≤ 8*n+1 by omega),coef,
    show res n x=8*n+1-8*x^4 by unfold res; omega]

theorem unfold_rect (hl : L ≤ size n) (hx : 0<X) (c : ℝ) :
    rect (shift (res n) c) L X = sumQ n L X (Icc 1 X) - L*c := by
  have he (x : ℕ) (h : x ∈ range L) : x^4 ≤ n := by
    have := Nat.pow_le_pow_left ((mem_range.mp h).le.trans hl) 4
    have := size_spec n
    omega
  rw [shift_rect hx,sum_congr rfl (fun x h => unfold_row (he x h) X),sum_comm]
  unfold sumQ raw
  simp_rw [sum_mul]

theorem raw_close {q : ℕ} (hl : L ≤ T) (hq : 0<q)
    (hx : T ≤ X) (hu : X ≤ 5*T) :
    |raw n L q * series (X/q) - L * (Local.b n q:ℝ) * series (5*T)| ≤ 6*q := by
  have ha : |raw n L q| ≤ L := by
    simpa only [raw,mul_one] using (abs_range (L:=L) (f:=trace n q) (fun i _ => trace_abs n q i))
  have he := mul_le_mul ha (series_diff ((Nat.div_le_self X q).trans hu)) (abs_nonneg _)
    (Nat.cast_nonneg _)
  rw [← abs_mul,mul_sub,abs_sub_comm] at he
  have hh := mul_le_mul (trace_err hq L n) (series_abs (5*T)) (abs_nonneg _) (by positivity)
  rw [← abs_mul,sub_mul] at hh
  have hd : (L:ℝ)*(2/(↑(X/q:ℕ)+1:ℝ)) ≤ 2*q := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have : (L:ℝ) < q*(↑(X/q:ℕ)+(1:ℝ)) :=
      by exact_mod_cast (hl.trans hx).trans_lt (Nat.lt_mul_div_succ _ hq)
    linarith
  rw [abs_le] at hh he ⊢
  unfold raw at *
  constructor <;> linarith only [hh,he,hd]

theorem sumQ_close {J : Finset ℕ} (hj : J ⊆ Icc 1 Y) (hl : L ≤ T) (ht : 0<T)
    (hx : T ≤ X) (hu : X ≤ 5*T) :
    |sumQ n L X J - L * center n T J| ≤ 6*(Y:ℝ)^2 := by
  rw [sumQ,center,← mul_assoc,mul_sum,sum_mul,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b := ∑ _q ∈ J, 6*(Y:ℝ))
  · apply sum_le_sum
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (hj hq)
    apply le_trans (raw_close hl hq₁ hx hu)
    gcongr
  · rw [sum_const,nsmul_eq_mul,sq,mul_left_comm (J.card:ℝ)]
    have h : J.card ≤ Y := by simpa using card_le_card hj
    gcongr

end
end A262954.BoxSum
