import ModSplit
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
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem coeff_abs (n d : ℕ) : |coeffAt n d 0 1| = ((blocked n d).card:ℝ)/d := by
  simp [coeffAt,abs_div,abs_mul,amp_chi]

theorem cyl_cost (hw : shallow n D) (hq : 0<q) (hs : Squarefree (q.gcd (8*n+1))) :
    q*|cyl n D q 0 1| ≤ LogBound.tau (8*n+1)*(LogBound.tau q)^2*av D 2 := by
  let S := (roughSet 2 D).filter (q∣·)
  let P := (8*n+1).divisors ×ˢ Icc 1 D
  let f (z : ℕ × ℕ) := LogBound.tau q^2* (LogBound.tau z.2^2/z.2)
  let F (z : ℕ × ℕ) := z.1*(q/q.gcd z.1*z.2)
  have hn (z) : 0≤f z := mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hf : ∑ z ∈ P, f z = LogBound.tau (8*n+1)*LogBound.tau q^2*av D 2 := by
    rw [sum_product]
    simp only [f,← mul_sum,sum_const,nsmul_eq_mul,av,LogBound.tau,mul_assoc]
    ring
  have hh : ∑ d ∈ S, ∑ z ∈ P with F z=d, f z ≤ ∑ z ∈ P, f z := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  rw [cyl,← sum_filter,← hf]
  apply le_trans _ hh
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg q)).trans
  rw [mul_sum]
  refine sum_le_sum fun d h => ?_
  obtain ⟨hd,hqd⟩ := mem_filter.mp h
  obtain ⟨hp,hl,ho⟩ := odd_mem.mp hd
  rw [coeff_abs]
  rcases (blocked n d).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · rw [hz,card_empty,Nat.cast_zero,zero_div,mul_zero]
    exact sum_nonneg fun _ _ => hn _
  let g := d.gcd (8*n+1)
  have hg : g∣8*n+1 := Nat.gcd_dvd_right ..
  have h₀ : g∣d := Nat.gcd_dvd_left ..
  obtain ⟨e,he⟩ := (show g∣d from Nat.gcd_dvd_left ..)
  have hc := gcd_rest hw hl ho (mem_filter.mp hx).2 he (show g=d.gcd _ from rfl)
  have h₁ : e∣d := by rw [he];exact dvd_mul_left ..
  obtain ⟨t,ht⟩ := reduced_div hq (show q∣g*e by rwa [← he])
  have h₂ : t∣d := dvd_trans (show t∣e by rw [ht];exact dvd_mul_left ..) h₁
  have ht' := Nat.pos_of_dvd_of_pos h₂ hp
  have hv : (g,t)∈P.filter (fun z => F z=d) := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,by omega⟩,
      mem_Icc.mpr ⟨ht',(Nat.le_of_dvd hp h₂).trans hl⟩⟩,by dsimp [F];rw [← ht,← he]⟩
  apply le_trans _ (single_le_sum (f:=f) (fun _ _ => hn _) hv)
  dsimp only [f]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh' := decompose_cost hq (Nat.pos_of_dvd_of_pos h₀ hp) ht' hg (odd_dvd ho h₁) hc ht hs
  rw [← he] at hh'
  unfold LogBound.tau
  exact_mod_cast hh'

end
end A262954.Window
