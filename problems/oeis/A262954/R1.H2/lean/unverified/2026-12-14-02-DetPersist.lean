import DetDelete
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
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}

theorem LargeAt.det_scale (g : LargeAt n w) (hw : 512≤w) (hd : D≤2*spanT n)
    (hf : F₀.card≤detCap (bits n) w) :
    F₀.card * (2*singleFee n D (windowAt n w) (2^capExp (bits n) w)) ≤ marginAt w^2 := by
  let s := capExp (bits n) w
  have he := exp_room g hw
  have hf' : (F₀.card:ℝ) ≤ 2^(bits n/4-128*w-7*s) := by exact_mod_cast hf
  have ha : (2:ℝ)^(bits n/4-4*w) ≤ windowAt n w := by exact_mod_cast g.width_min
  have h₀ : 0<(windowAt n w:ℝ) := (by positivity : (0:ℝ)<2^(bits n/4-4*w)).trans_le ha
  have hn : 0≤8*logPrice n D^2*har D^2 := by positivity
  rw [show 2*singleFee n D (windowAt n w) (2^capExp (bits n) w) =
      (8*logPrice n D^2*har D^2)*(2^s)^7/windowAt n w by unfold singleFee s;ring,
    ← mul_div_assoc,div_le_iff₀ h₀]
  apply (mul_le_mul hf' (mul_le_mul_of_nonneg_right (g.det_factor hd)
    (by positivity : (0:ℝ)≤(2^s)^7)) (by positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) (margin_min g.wide) 2) ha
    (by positivity) (by positivity))
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold s;omega)

def detPersistent (n w : ℕ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
    ∀ F : Finset ℤ, F.card≤detCap (bits n) w →
    2*marginAt w^2 < ∑ v∈surviving n d (windowAt n w) (smallG (bits n) w) (freq z) F,
      crossTerm n d v

theorem det_persist (g : LargeAt n w) (hw : 512≤w) (he : w=rankBits n)
    (hs : shallow n (2*spanT n)) (hc : coupled n w) : detPersistent n w := by
  obtain ⟨d,hd,z,hz,ht⟩ := hc
  refine ⟨d,hd,z,hz,fun F hf => ?_⟩
  have hl := (mem_Icc.mp hd).2
  have h₁ := g.det_scale hw hl hf
  have h₂ := frame_delete (fun p hp h => hs p hp (h.trans hl) : shallow n d)
    (g.cap_tau he (by omega) hl)
    ((by positivity : 0<2^(bits n/4-4*w)).trans_le g.width_min) (freq z) F (smallG (bits n) w)
  linarith only [ht,h₁,h₂]

end
end A262954.Window

