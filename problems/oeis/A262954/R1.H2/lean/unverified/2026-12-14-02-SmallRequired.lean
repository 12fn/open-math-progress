import GcdMass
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
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

variable {G : ℕ}

theorem slice_large (hb : b∈slice q W t) : W<2*q := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hb).1
  have hh := (mem_red.mp h₁).1
  obtain ⟨ha,hl⟩ := (Wide.band_iff hh).mp h₂
  exact (Nat.le_mul_of_pos_right W (show 0 < min b (q-b) by omega)).trans_lt hl

theorem pair_distinct (hw : 2*G≤W) (hg : q.gcd p<G) (hb : b∈slice q W t) : q≠p := by
  intro h
  subst p
  rw [Nat.gcd_self] at hg
  have := slice_large hb
  omega

def coupled (n w : ℕ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
    3*marginAt w^2 < smallCorr n d (windowAt n w) (smallG (bits n) w) (freq z)

theorem small_required (g : LargeAt n w) (hw : 512≤w) (he : w=rankBits n)
    (hs : shallow n (2*spanT n)) (hb : burst n (64*w) (scaleUp w)) : coupled n w := by
  obtain ⟨d,hd,z,hz,ht⟩ := hb
  refine ⟨d,hd,z,hz,?_⟩
  have hl := (mem_Icc.mp hd).2
  have hu : 0 < marginAt w := (by positivity : (0:ℝ)<1/2^(22*w)).trans_le (margin_min g.wide)
  have ha : 2*marginAt w < ‖sweep n d (windowAt n w) 0 1 (freq z)‖ := by
    rw [marginAt,mul_div_cancel₀ _ (by norm_num)]
    exact ht
  have h₁ := pow_lt_pow_left₀ ha (by positivity) (by decide : 2≠0)
  have h₂ := shared_limit g hw he hl (fun p hp h => hs p hp (h.trans hl)) (freq z)
  have h₃ := sweep_split n d (windowAt n w) (smallG (bits n) w) (freq z)
  linarith only [h₁,h₂,h₃]

theorem coupled_of (hc : candidate n) (hw : 512≤rankBits n) :
    n∈flaggedAll (bits n) (rankBits n) ∨
    (n∈strong (bits n) (rankBits n) ∧ coupled n (rankBits n)) := by
  have hu : 64≤rankBits n := by omega
  have hj : joint n (rankBits n) := hc.2.2.2.2 hu
  unfold joint at hj
  refine hj.imp_right fun h => And.intro h.2 ?_
  exact small_required (make_large hu) hw rfl hc.2.2.1 h.1

end
end A262954.Window

