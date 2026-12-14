import R3ah
open OMA.S_oeis_a262954
namespace A262954

namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

variable {T : Finset ℕ} {R : ℕ} {c u E : ℚ}

def osc (n Z : ℕ) (c : ℚ) (i : ℕ) :=
  whole Z (Sift.residual n i)/c - 1

def tailFun (n Z : ℕ) (T : Finset ℕ) (i : ℕ) := high Z T (Sift.residual n i)

theorem inv_small (hu : 0 < u) (hc : 1 ≤ u*c) : 0 < c ∧ 1/c ≤ u := by
  have ht : 0 < c := pos_of_mul_pos_right (zero_lt_one.trans_le hc) hu.le
  exact ⟨ht,(div_le_iff₀ ht).mpr hc⟩

theorem osc_abs (hz : 1 < Z) (hy : 8*n+1 ≤ Z^k)
    (hu : 1 ≤ u) (hc : 1 ≤ u*c) (i : ℕ) : |osc n Z c i| ≤ 2*2^k*u := by
  obtain ⟨hp,hv⟩ := inv_small (zero_lt_one.trans_le hu) hc
  have h := whole_abs hz (SplitSieve.res_pos n i)
    (by unfold Sift.residual; omega : Sift.residual n i ≤ Z^k)
  apply le_trans (abs_sub ..)
  rw [abs_div,abs_one,abs_of_pos hp,div_eq_mul_one_div]
  have hm := mul_le_mul h hv (by positivity) (by positivity)
  linarith only [hm,one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=k)) hu]

theorem osc_total (hu : 0 < u) (hc : 1 ≤ u*c)
    (hn : (2*H)^4 ≤ n) (hf : ¬GoalAt n) (Z : ℕ) :
    ∑ i ∈ candidates n H (primesTo Z), osc n Z c i ≤
      u - (candidates n H (primesTo Z)).card := by
  obtain ⟨hp,hv⟩ := inv_small hu hc
  rw [show (∑ i ∈ candidates n H (primesTo Z), osc n Z c i) =
      (∑ i ∈ candidates n H (primesTo Z), whole Z (Sift.residual n i))/c -
      (candidates n H (primesTo Z)).card by
        simp only [osc,sum_sub_distrib,sum_div,sum_const,nsmul_eq_mul,mul_one]]
  exact sub_le_sub ((div_le_div_of_nonneg_right (whole_total hn hf Z) hp.le).trans hv) le_rfl

theorem osc_row (hu : 1 ≤ u) (hc : 1 ≤ u*c)
    (hm : smooth Z m) (hr : r < m)
    (ht : T ⊆ Icc 1 R) (hj : R ≤ cutoff j)
    (hl : ∀ i < H, 8*(point n i)^4+R^2 ≤ 8*n)
    (h₁ : 1 ≤ A*(H/(m:ℚ))) (h₂ : R*2^(240*j) ≤ A*(H/(m:ℚ)))
    (h₃ : |∑ i ∈ line H m r, tailFun n Z T i| ≤ (H/(m:ℚ))*A)
    (he : c = mainTerm Z n T) :
    |∑ i ∈ line H m r, osc n Z c i| ≤ H/(m:ℚ)*(3*A*u) := by
  subst c
  obtain ⟨hp,hv⟩ := inv_small (zero_lt_one.trans_le hu) hc
  have h := line_main hm hr ht hj hl
  rw [sum_sub_distrib] at h
  unfold tailFun at h₃
  have hi : |(∑ i ∈ line H m r, whole Z (Sift.residual n i)) -
      H/(m:ℚ)*mainTerm Z n T| ≤ 2*(A*(H/(m:ℚ))) := by
    rw [abs_le] at h h₃ ⊢
    constructor <;> linarith only [h,h₃,h₂]
  have hv' := mul_le_mul hi hv (by positivity) (by linarith)
  rw [← div_eq_mul_one_div,← abs_of_pos hp,← abs_div,abs_of_pos hp] at hv'
  rw [sub_div,mul_div_cancel_right₀ _ hp.ne'] at hv'
  unfold osc
  rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one]
  have hi' := line_error H hr
  rw [abs_le] at hv' hi' ⊢
  constructor <;> linarith only [hv',hi',one_le_mul_of_one_le_of_one_le h₁ hu]


theorem flat_osc {a : ℕ} (hu : 1 ≤ u) (hc : 1 ≤ u*mainTerm (cutoff j) n T)
    (ht : T ⊆ Icc 1 R) (hR : 0 < R) (hj : R ≤ cutoff a)
    (hl : ∀ i < H, 8*(point n i)^4+R^2 ≤ 8*n)
    (hE : 0 < E) (htot : E*(cutoff j:ℚ)^L*(R*2^(240*a)) ≤ H)
    (hf : flat H (cutoff j) L (tailFun n (cutoff j) T) (1/E)) :
    flat H (cutoff j) L (osc n (cutoff j) (mainTerm (cutoff j) n T)) (3*(1/E)*u) := by
  intro m hm hs r hr
  have hp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (m:ℚ) ≤ (cutoff j:ℚ)^L := by exact_mod_cast hm
  have hb : (R:ℚ)*2^(240*a) ≤ 1/E*(H/(m:ℚ)) := by
    have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hE.le)
      (show 0 ≤ (R:ℚ)*2^(240*a) by positivity)).trans htot
    rw [div_mul_div_comm,one_mul,le_div_iff₀ (by positivity)]
    rwa [mul_comm _ (E*m)]
  have ha := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hR : (1:ℚ) ≤ R) (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=240*a))
  exact osc_row hu hc hs hr ht hj hl (ha.trans hb) hb (hf m hm hs r hr) rfl

theorem envelope_upper {w : ℚ} (hu : 1 ≤ u) (hw : 1 ≤ w)
    (he : 48*u*w^2 ≤ E) (hq : 0 < Q)
    (hq' : 64*(2:ℚ)^k*u*w*w^Q ≤ (Q:ℚ)^L) :
    8*w*envelope (3*(1/E)*u) (2*2^k*u) Q L w ≤ 1 := by
  have hw' := zero_lt_one.trans_le hw
  have hu' := zero_lt_one.trans_le hu
  have hp : 0 < E := lt_of_lt_of_le (by positivity) he
  have h₁ : 8*w*(3*(1/E)*u*w) ≤ 1/2 := by
    field_simp
    linarith only [he]
  have h₂ : 8*w*(2*(2*2^k*u)*w^Q/(Q:ℚ)^L) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hq']
  unfold envelope
  linarith only [h₁,h₂]


theorem solve_flat {a : ℕ}
    (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ (cutoff j)^k)
    (ht : T ⊆ Icc 1 R) (hR : 0 < R) (hj : R ≤ cutoff a)
    (hl : ∀ i < H, 8*(point n i)^4+R^2 ≤ 8*n)
    (hu : 1 ≤ u) (hc : 1 ≤ u*mainTerm (cutoff j) n T)
    (h₁ : (cutoff j)^498 ≤ H) (h₂ : (cutoff j)^L ≤ H)
    (h₃ : 8*u*2^(120*j) ≤ H)
    (he : 48*u*((2:ℚ)^(120*j))^2 ≤ E)
    (hq : 0 < Q) (hq' : 64*(2:ℚ)^k*u*2^(120*j)*(2^(120*j))^Q ≤ (Q:ℚ)^L)
    (htot : E*(cutoff j:ℚ)^L*(R*2^(240*a)) ≤ H)
    (hf : flat H (cutoff j) L (tailFun n (cutoff j) T) (1/E)) : GoalAt n := by
  by_contra hn'
  have hw : 1 ≤ (2:ℚ)^(120*j) := one_le_pow₀ (by norm_num)
  have hu' := zero_lt_one.trans_le hu
  have hE : 0 < E := lt_of_lt_of_le (by positivity) he
  have hg := flat_osc hu hc ht hR hj hl hE htot hf
  have hs := sieve_flat (by positivity) (by positivity) hq h₂
    (fun i _ => osc_abs (cutoff_le j) hy hu hc i) hg n
  have hh := mul_le_mul_of_nonneg_left (envelope_upper hu hw he hq hq')
    (Nat.cast_nonneg (α:=ℚ) H)
  have hi := mul_le_mul_of_nonneg_left
    ((abs_le.mp hs).1.trans (osc_total hu' hc hn hn' (cutoff j)))
    (show 0 ≤ (2:ℚ)^(120*j) by positivity)
  have hm : (H:ℚ) ≤ 2*2^(120*j)*(candidates n H (primesTo (cutoff j))).card :=
    by exact_mod_cast many_rough n j h₁
  have hp := lt_of_lt_of_le (show 0 < 8*u*2^(120*j) by positivity) h₃
  linarith only [hp,h₃,hh,hi,hm]

end
end Bilinear

end A262954
