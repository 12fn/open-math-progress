import RootError
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)

theorem blocked_even (he : e%2≠1) (n : ℕ) : blocked n e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have ht := ((mem_filter.mp hx).2).of_dvd (by omega : 2∣e)
  unfold Nat.ModEq at ht
  omega

theorem rootCharge_sum (R n : ℕ) : ∑ q ∈ Icc 1 R, rootCharge n q ≤ R*rootLight n R := by
  have he := Arc.hyp_sum R (fun e _ => ((blocked n e).card:ℝ))
  rw [rootLight,show MainWeight.roughSet 2 R=(Icc 1 R).filter (fun d => d%2=1) by
    ext d; rw [Wide.odd_mem,mem_filter,mem_Icc];omega,sum_filter,mul_sum]
  unfold rootCharge
  rw [he]
  refine sum_le_sum fun e hh => ?_
  have hp := (mem_Icc.mp hh).1
  by_cases ho : e%2=1
  · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,if_pos ho,toll,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hd : 1≤e.divisors.card := Finset.card_pos.mpr
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
    unfold LogBound.tau
    rw [mul_right_comm,← mul_assoc]
    exact_mod_cast Nat.mul_le_mul_right (blocked n e).card ((Nat.div_mul_le_self R e).trans
      (Nat.le_mul_of_pos_right _ hd))
  simp [ho,blocked_even ho]

theorem segment_tight (hn : 2*H^4≤n) (hH : 0<H) (hq : 0<q) (hd : (8*n).sqrt ≤ D) :
    |(∑ x ∈ range H, Arc.segment n q x) - (∑ x ∈ range H,trace n q x)*series D| ≤ 2*q/H := by
  rw [sum_mul,← sum_sub_distrib]
  apply le_trans (b:=(H:ℝ)*(2*(q:ℝ)/H^2))
  · apply Local.abs_range
    intro i hi
    rw [Arc.segment,← mul_sub,abs_mul,abs_sub_comm]
    have hd' : cut n i / q ≤ D := (Nat.div_le_self ..).trans
      ((Nat.sqrt_le_sqrt (by omega : 8*(n-i^4) ≤ 8*n)).trans hd)
    apply le_trans (mul_le_mul (Arc.trace_abs _ _ _) (series_diff hd') (abs_nonneg _) zero_le_one)
    rw [one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : H^2 ≤ cut n i := by
      rw [Arc.cut,Nat.le_sqrt',← pow_mul]
      have := Nat.pow_le_pow_left hi.le 4
      change H^4 ≤ _
      omega
    have h : (H:ℝ)^2 < q*(↑(cut n i / q:ℕ) + (1:ℝ)) :=
      by exact_mod_cast hc.trans_lt (Nat.lt_mul_div_succ _ hq)
    linarith
  exact le_of_eq (by field_simp)

end
end A262954.Window
