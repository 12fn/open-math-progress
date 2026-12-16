import ClassClose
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

def collectNear (n D g W L : ℕ) := ∑ d∈dset D g,
  ∑ a ∈ closeRoots n d L, kernelCap W d 0 a

theorem collectNear_start (hw : 0<W) (n D g : ℕ) :
    collectNear n D g W W ≤ 4/(W:ℝ)*howClose n D g W := by
  rw [collectNear,howClose,mul_sum]
  refine sum_le_sum fun d hd => ?_
  apply (sum_le_sum (s:=closeRoots n d W) (fun a _ =>
    kernelCap_all (mem_dset.mp hd).1 hw 0 a)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem collectNear_next (hw : 0<W) (hl : 0<L) (n D g : ℕ) :
    collectNear n D g W (2*L) ≤ collectNear n D g W L + 2/(L:ℝ)*howClose n D g (2*L) := by
  rw [collectNear,collectNear,howClose,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hs : closeRoots n d L ⊆ closeRoots n d (2*L) :=
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_of_lt_of_le (mem_filter.mp ha).2 (by omega)⟩
  rw [← sum_sdiff hs,add_comm]
  refine add_le_add le_rfl ?_
  have he := sum_le_sum (s:=closeRoots n d (2*L) \ closeRoots n d L)
    (f:=fun a => kernelCap W d 0 a) (g:=fun _ => 2/(L:ℝ)) (fun a ha => by
      obtain ⟨h,hn⟩ := mem_sdiff.mp ha
      exact kernelCap_dist (mem_dset.mp hd).1 hw (le_of_not_gt fun hh =>
        hn (mem_filter.mpr ⟨(mem_filter.mp h).1,hh⟩)) hl)
  rw [sum_const,nsmul_eq_mul,mul_comm _ (2/(L:ℝ))] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity))

theorem collectNear_bound (hw : 0<W) (hg : 0<g) (ht : TauCap n D u) (k : ℕ) :
    collectNear n D g W (2^k*W) ≤ 16*u*(blocked n g).card *
      (2/W + ((k:ℝ)+1)/g - 1/(↑(2^k*W:ℕ):ℝ)) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    apply (collectNear_start hw ..).trans
    apply (mul_le_mul_of_nonneg_left (howClose_le ht hg W) (by positivity : (0:ℝ)≤4/W)).trans_eq
    push_cast;field_simp;ring
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have hp : 0<2^k*W := by positivity
    apply (collectNear_next hw hp ..).trans
    apply (add_le_add ih (mul_le_mul_of_nonneg_left (howClose_le ht hg (2*(2^k*W)))
      (by positivity : (0:ℝ)≤2/↑(2^k*W:ℕ)))).trans_eq
    push_cast;field_simp;ring

theorem nearCost_sum (hw : 0<W) (hg : 0<g) (ht : TauCap n D u) (hk : D<2^k*W) :
    ∑ d∈dset D g, nearCost n W d ≤ 16*u*(blocked n g).card * (2/W + ((k:ℝ)+1)/g) := by
  have he : ∑ d∈dset D g, nearCost n W d = collectNear n D g W (2^k*W) := by
    refine sum_congr rfl fun d hd => ?_
    have hq := mem_dset.mp hd
    rw [nearCost,closeRoots,filter_true_of_mem]
    intro a _
    have := dist_half hq.1 0 a
    omega
  rw [he]
  have := ht.nn
  exact (collectNear_bound hw hg ht k).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))

end
end A262954.Window

