import DeletePrice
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

def persistentPrefix (n w : ℕ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
    ∀ A : Finset Index, A.card ≤ deleteCap (bits n) w →
      marginAt w < ‖∑ v ∈ ({v ∈ tones d (windowAt n w) | freq v ≤ freq z} \ A),
        atom n d 0 1 v‖

theorem persistent (g : LargeAt n w) (hs : shallow n (2*spanT n))
    (hb : burst n (64*w) (scaleUp w)) : persistentPrefix n w := by
  obtain ⟨d,hd,z,hz,ht⟩ := hb
  have hh := (mem_Icc.mp hd).2
  have hw : 0<windowAt n w := (by positivity : 0<2^(bits n/4-4*w)).trans_le g.width_min
  have hu : 0 < marginAt w := (by positivity : (0:ℝ)<1/2^(22*w)).trans_le (margin_min g.wide)
  refine ⟨d,hd,z,hz,fun A ha => ?_⟩
  apply survives_log (fun p hp h => hs p hp (h.trans hh) : shallow n d) hw hu.le
    (deletion_cost g hh ha)
  rw [marginAt,mul_div_cancel₀ _ (by norm_num)]
  exact ht

theorem prefix_large (g : LargeAt n w) (hp : persistentPrefix n w) :
    ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
      deleteCap (bits n) w < ({v ∈ tones d (windowAt n w) |
        freq v ≤ freq z ∧ atom n d 0 1 v ≠ 0} : Finset Index).card := by
  obtain ⟨d,hd,z,hz,h⟩ := hp
  have hu : 0 < marginAt w := (by positivity : (0:ℝ)<1/2^(22*w)).trans_le (margin_min g.wide)
  refine ⟨d,hd,z,hz,?_⟩
  by_contra! hl
  specialize h _ hl
  rw [sum_eq_zero,norm_zero] at h
  · exact hu.not_gt h
  intro v hv
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hv₁⟩ := mem_filter.mp hv
  by_contra hn
  exact hv' (mem_filter.mpr ⟨hv,hv₁,hn⟩)

def concentrated (n w : ℕ) :=
  n ∈ flaggedAll (bits n) w ∨ (n ∈ strong (bits n) w ∧ persistentPrefix n w)

theorem concentrated_of (hc : candidate n) (hw : 64≤rankBits n) :
    concentrated n (rankBits n) := by
  unfold concentrated
  have hj := hc.2.2.2.2 hw
  unfold joint at hj
  exact Or.imp_right (fun h => And.intro h.2 (persistent (make_large hw) hc.2.2.1 h.1)) hj

end
end A262954.Window
