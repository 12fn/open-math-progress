import WeightedPiece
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
theorem weighted_cyl (hw : shallow n D) (hq : 0<q) :
    q*|cyl n D q 0 1| * LogBound.tau (q.gcd (8*n+1))^3 ≤ taxedSum n D q (8*n+1)*(LogBound.tau q^3*av D 2) := by
  let S := (roughSet 2 D).filter (q∣·)
  let P := (8*n+1).divisors ×ˢ Icc 1 D
  let f (z : ℕ × ℕ) := taxed n D q z.1 * (LogBound.tau q^3* (LogBound.tau z.2^2/z.2))
  let F (z : ℕ × ℕ) := z.1*(q/q.gcd z.1*z.2)
  have hn (z) : 0≤f z := mul_nonneg (taxed_nn ..) (mul_nonneg
    (pow_nonneg (tau_pos _) _) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
  have hf : ∑ z ∈ P, f z = taxedSum n D q (8*n+1)*(LogBound.tau q^3*av D 2) := by
    rw [sum_product,taxedSum,sum_mul,av]
    exact sum_congr rfl fun g _ => by simp only [f,mul_sum]
  have hh : ∑ d ∈ S, ∑ z ∈ P with F z=d, f z ≤ ∑ z ∈ P, f z := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  rw [cyl,← sum_filter,← hf]
  apply le_trans _ hh
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..)
    (Nat.cast_nonneg q)) (pow_nonneg (tau_pos _) _)).trans
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun d h => ?_
  obtain ⟨hd,hqd⟩ := mem_filter.mp h
  obtain ⟨hp,hl,ho⟩ := odd_mem.mp hd
  rw [coeff_abs]
  rcases (blocked n d).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · rw [hz,card_empty,Nat.cast_zero,zero_div,mul_zero,zero_mul]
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

  have heq : q.gcd (8*n+1) = q.gcd g := by
    unfold g
    rw [← Nat.gcd_assoc,Nat.gcd_eq_left hqd]
  rw [heq]
  have h' := local_ratio hq (Nat.pos_of_dvd_of_pos h₀ hp) ht'
    ((Nat.le_of_dvd hp h₀).trans hl) hg (odd_dvd ho h₁) hc ht
  rw [← he] at h'
  exact h'

def logPrice (n D : ℕ) := rev (8*n+1)^14*har D^4

theorem logPrice_nn (n D : ℕ) : 0≤logPrice n D := by unfold logPrice;positivity

theorem cyl_log (hw : shallow n D) (hq : 0<q) (hs : Squarefree (q.gcd (8*n+1))) :
    q*|cyl n D q 0 1| ≤ logPrice n D * LogBound.tau q^3 := by
  have ht := weighted_cyl hw hq
  have ha := taxed_bound hw (dvd_refl _) hs
  have hx := av_le D 2
  have hv : 0≤av D 2 := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hp : 0<LogBound.tau (q.gcd (8*n+1)) :=
    zero_lt_one.trans_le (tau_min (Nat.gcd_pos_of_pos_left _ hq))
  have hh := mul_le_mul ha (mul_le_mul_of_nonneg_left hx (pow_nonneg (tau_pos q) 3))
    (mul_nonneg (pow_nonneg (tau_pos _) _) hv)
    (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (rev_nn _) _))
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  apply (ht.trans hh).trans_eq
  rw [logPrice]
  ring

end
end A262954.Window
