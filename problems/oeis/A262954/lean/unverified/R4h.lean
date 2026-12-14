import R4f
open OMA.S_oeis_a262954
namespace A262954

namespace LowFreq
open Finset Sift Bilinear MainWeight Wave
open Bands (window predict signed modSet)
open scoped Classical ComplexConjugate
noncomputable section
variable {n i j k d a h m r b p s K L A W H Z X Y q : ℕ}
variable {f g : ℕ → ℂ} {B : ℝ}

def smear (W A : ℕ) : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, f, b => ∑ t ∈ range A, f (b+t)
  | q+1, f, b => (∑ k ∈ range W, smear W A q f (b+k)) / (W:ℂ)

theorem range_norm (f : ℕ → ℂ) (h : ∀ i < L, ‖f i‖ ≤ B) :
    ‖∑ i ∈ range L, f i‖ ≤ L*B := by
  apply le_trans (norm_sum_le ..)
  exact (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans_eq (by simp)

theorem inner_error (hf : ∀ i < L, ‖f i‖ ≤ B) (hb : b+A ≤ L) :
    ‖(∑ i ∈ range L, f i) - ∑ i ∈ range A, f (b+i)‖ ≤ ↑(L-A)*B := by
  have he : ∑ i ∈ range L, f i =
      (∑ i ∈ range b, f i) + (∑ i ∈ range A, f (b+i)) +
      ∑ i ∈ range (L-(b+A)), f (b+A+i) := by
    rw [← sum_range_add,← sum_range_add,Nat.add_sub_of_le hb]
  rw [he,add_right_comm,add_sub_cancel_right]
  have hl := range_norm f (L:=b) (fun i hi => hf i (by omega))
  have hr := range_norm (fun i => f (b+A+i)) (L:=L-(b+A)) (fun i hi => hf _ (by omega))
  apply le_trans ((norm_add_le ..).trans (add_le_add hl hr))
  rw [← add_mul,← Nat.cast_add,show b+(L-(b+A))=L-A by omega]

theorem smear_error (hw : 0 < W) (hf : ∀ i < L, ‖f i‖ ≤ B)
    (hb : b+A+q*W ≤ L) :
    ‖(∑ i ∈ range L, f i) - smear W A q f b‖ ≤ ↑(L-A)*B := by
  induction q generalizing b with
  | zero => exact inner_error hf (by omega)
  | succ q ih =>
    rw [Nat.succ_mul] at hb
    let C := ∑ i ∈ range L, f i
    have hu : (∑ k ∈ range W, (C - smear W A q f (b+k)))/(W:ℂ) =
        C - smear W A (q+1) f b := by
      rw [smear,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,
        mul_div_cancel_left₀ _ (by exact_mod_cast hw.ne' : (W:ℂ) ≠ 0)]
    change ‖C - _‖ ≤ _
    rw [← hu,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm _ (W:ℝ)]
    exact range_norm _ fun k hk => ih (by omega)


theorem smear_congr (hf : ∀ i < L, f i = g i) (hb : b+A+q*W ≤ L) :
    smear W A q f b = smear W A q g b := by
  induction q generalizing b with
  | zero =>
    rw [smear,smear]
    exact sum_congr rfl fun i hi => hf _ (by have := mem_range.mp hi; omega)
  | succ q ih =>
    rw [Nat.succ_mul] at hb
    rw [smear,smear]
    congr 1
    exact sum_congr rfl fun i hi => ih (by have := mem_range.mp hi; omega)

theorem smear_sum {α : Type} (S : Finset α) (F : α → ℕ → ℂ) (W A q b : ℕ) :
    smear W A q (fun i => ∑ x ∈ S, F x i) b = ∑ x ∈ S, smear W A q (F x) b := by
  induction q generalizing b with
  | zero => simp only [smear]; rw [sum_comm]
  | succ q ih => simp only [smear,ih,sum_div]; rw [sum_comm]

theorem smear_mul (c : ℂ) (f : ℕ → ℂ) (W A q b : ℕ) :
    smear W A q (fun i => c * f i) b = c * smear W A q f b := by
  induction q generalizing b with
  | zero => simp only [smear,mul_sum]
  | succ q ih => simp only [smear,ih,← mul_sum,mul_div_assoc]

def kernel (W A q : ℕ) (t : ℝ) := G A t * (G W t / W)^q

theorem smear_e (t : ℝ) (W A q b : ℕ) :
    smear W A q (fun i => e (i*t)) b = e (b*t)*kernel W A q t := by
  induction q generalizing b with
  | zero =>
    simp only [smear,Nat.cast_add,add_mul,e_add,← mul_sum,kernel,pow_zero,mul_one,G]
  | succ q ih =>
    simp only [smear,ih,Nat.cast_add,add_mul,e_add,← sum_mul,← mul_sum,kernel,pow_succ]
    unfold G
    ring

theorem smear_char (t : ℝ) (W A q a : ℕ) :
    smear W A q (fun i => e (((i:ℝ)-a)*t)) 0 =
      e (-(a:ℝ)*t) * kernel W A q t := by
  simp only [sub_eq_neg_add,add_mul,e_add]
  rw [smear_mul,smear_e,Nat.cast_zero,zero_mul,e_zero,one_mul]

end
end LowFreq


end A262954
