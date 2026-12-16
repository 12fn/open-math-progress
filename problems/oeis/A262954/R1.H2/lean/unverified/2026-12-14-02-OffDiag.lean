import AtomPair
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

def offDiag (S : Finset Index) (f : Index → ℂ) :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (f i * conj (f j)).re

theorem sq_off (S : Finset Index) (f : Index → ℂ) :
    ‖∑ i ∈ S,f i‖^2 = offDiag S f + ∑ i ∈ S,‖f i‖^2 := by
  have he (x : ℂ) : ‖x‖^2 = (x * conj x).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [he,map_sum,sum_mul_sum,Complex.re_sum,offDiag,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Complex.re_sum,he]
  exact (sum_erase_add _ _ hi).symm

theorem off_required (g : LargeAt n w) (hs : shallow n (2*spanT n))
    (hb : burst n (64*w) (scaleUp w)) :
    ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
      3*marginAt w^2 < offDiag {v ∈ tones d (windowAt n w) | freq v ≤ freq z}
        (atom n d 0 1) := by
  obtain ⟨d,hd,z,hz,ht⟩ := hb
  refine ⟨d,hd,z,hz,?_⟩
  let S := {v ∈ tones d (windowAt n w) | freq v ≤ freq z}
  have hu : 0 < marginAt w := (by positivity : (0:ℝ)<1/2^(22*w)).trans_le (margin_min g.wide)
  have hh := (mem_Icc.mp hd).2
  have hw : 0<windowAt n w := (by positivity : 0<2^(bits n/4-4*w)).trans_le g.width_min
  have hc := deletion_cost g hh (show 1≤deleteCap (bits n) w by unfold deleteCap;exact Nat.one_le_pow _ _ (by decide))
  rw [Nat.cast_one,one_mul] at hc
  have hl := fixed_log (fun p hp h => hs p hp (h.trans hh) : shallow n d) hw
  have he := le_of_mul_le_mul_left (hl.trans hc) (show (0:ℝ)<windowAt n w by positivity)
  have hn : (∑ v ∈ S, ‖atom n d 0 1 v‖^2) ≤ marginAt w^2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)).trans he
  have ha : 2*marginAt w < ‖∑ v ∈ S,atom n d 0 1 v‖ := by
    rw [marginAt,mul_div_cancel₀ _ (by norm_num)]
    exact ht
  have hx := pow_lt_pow_left₀ ha (by positivity) (by decide : 2≠0)
  rw [sq_off] at hx
  change 3*marginAt w^2 < offDiag S _
  linarith only [hn,hx]

end
end A262954.Window
