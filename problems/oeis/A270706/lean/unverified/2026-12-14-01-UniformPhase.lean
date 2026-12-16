import Length
import Verified
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def root512 : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑(512:ℕ))
lemma root512_primitive : IsPrimitiveRoot root512 512 := Complex.isPrimitiveRoot_exp _ (by decide)
def tone (m j : ℕ) : ℝ := ((root512^m)^j).re

lemma tone_filter {m k d : ℕ} (hm : Even m) (hl : m < 2*k) (hd : 2*k*d = 512) :
    ∑ j ∈ range k, tone m (d*j) = if m = 0 then (k:ℝ) else 0 := by
  by_cases h : m = 0
  · simp [h,tone]
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun e => by rw [e] at hd;omega
  have hm0 : 0 < m*d := Nat.mul_pos (by omega) hd0
  have hml : m*d < 512 := hd ▸ Nat.mul_lt_mul_of_pos_right hl hd0
  let w := root512^(m*d)
  have hw : w^k = 1 := by
    rw [show w = root512^(m*d) from rfl,←pow_mul,root512_primitive.pow_eq_one_iff_dvd]
    obtain ⟨t,ht⟩ := hm
    exact ⟨t,by rw [ht,←hd];ring⟩
  have hne : w ≠ 1 := by
    unfold w
    rw [Ne,root512_primitive.pow_eq_one_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt hm0 hml
  have h2 := geom_sum_mul w k
  rw [hw,sub_self] at h2
  have h3 := congrArg Complex.re ((mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hne))
  rw [Complex.re_sum,Complex.zero_re] at h3
  rw [if_neg h,←h3]
  refine sum_congr rfl fun j _ => ?_
  simp only [tone,w,pow_mul]

def signal (n H B a j : ℕ) : ℝ :=
  ∑ i ∈ track n H B a,tone (countAt n i) j

def free (n H B a : ℕ) := (track n H B a).filter fun i => countAt n i = 0

lemma signal_total {n H B a k d : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hu : 8*n+1 < (max 7 (B+1))^(2*k)) (hd : 2*k*d = 512) :
    ∑ j ∈ range k, signal n H B a (d*j) = ((free n H B a).card:ℝ)*k := by
  unfold signal
  rw [sum_comm]
  have h := sum_congr (s₁ := track n H B a) rfl fun i hi =>
    tone_filter (track_value hn ha hu hi).1 (track_value hn ha hu hi).2.1 hd
  rw [h,←sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma free_few {n H B a : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hf : ¬DoubleRep n) : (free n H B a).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨u,hu,eu⟩ := (track_value hn ha (fits_cap hn) hi).2.2 hi'
  obtain ⟨v,hv,ev⟩ := (track_value hn ha (fits_cap hn) hj).2.2 hj'
  have e : u = v := by by_contra ne;exact hf ⟨u,v,hu,hv,ne⟩
  rw [e,ev] at eu
  omega


lemma signal_fold {n H B a j : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hj : j ≤ 256) : signal n H B a (256-j) = signal n H B a j := by
  refine sum_congr rfl fun i hi => ?_
  have hm := (track_value hn ha (fits_cap hn) hi).1
  let z := root512^(countAt n i)
  have hw : z^256 = 1 := by
    unfold z
    rw [←pow_mul,root512_primitive.pow_eq_one_iff_dvd]
    obtain ⟨u,hu⟩ := hm
    omega
  have h1 : z^j * z^(256-j) = 1 := by rw [←pow_add,Nat.add_sub_of_le hj,hw]
  have h2 : ‖z^j‖ = 1 := by simp [z,norm_pow,root512_primitive.norm'_eq_one (by decide)]
  change (z^(256-j)).re = (z^j).re
  rw [←inv_eq_of_mul_eq_one_right h1,Complex.inv_re,Complex.normSq_eq_norm_sq,h2,one_pow,div_one]

lemma signal_min {n H B a k d : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hu : 8*n+1 < (max 7 (B+1))^(2*k)) (hd : 2*k*d = 512) (hk : 1 < k)
    (hf : ¬DoubleRep n)
    (hl : ((k:ℝ)-1)*(track n H B a).card ≤ 512*(((track n H B a).card:ℝ)-k)) :
    ∃ j ∈ Icc 1 128, 512*signal n H B a j ≤ -((track n H B a).card:ℝ) := by
  by_contra! h
  have h0 : 0 < d := Nat.pos_of_ne_zero fun e => by rw [e] at hd;omega
  let s := (range k).erase 0
  have hc : s.card = k-1 := by unfold s;rw [card_erase_of_mem
    (mem_range.mpr (by omega : 0 < k)),card_range]
  have he : s.Nonempty := ⟨1,mem_erase.mpr ⟨by decide,mem_range.mpr hk⟩⟩
  have h' (j : ℕ) (hj : j ∈ s) :
      -((track n H B a).card:ℝ) < 512*signal n H B a (d*j) := by
    obtain ⟨hj,hj'⟩ := mem_erase.mp hj
    have h1 : 0 < d*j := Nat.mul_pos h0 (by omega)
    have h2 := Nat.mul_lt_mul_of_pos_left (mem_range.mp hj') h0
    rw [mul_comm d k] at h2
    rw [mul_assoc] at hd
    by_cases hle : d*j ≤ 128
    · exact h _ (mem_Icc.mpr ⟨h1,hle⟩)
    · rw [←signal_fold hn ha (show d*j ≤ 256 by omega)]
      exact h _ (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hs := sum_lt_sum_of_nonempty he h'
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,←mul_sum] at hs
  have hz : signal n H B a (d*0) = (track n H B a).card := by simp [signal,tone]
  have heq : (∑ j ∈ s, signal n H B a (d*j)) + 0 = (free n H B a).card*(k:ℝ) -
      (track n H B a).card := by
    rw [add_zero,eq_sub_iff_add_eq,←signal_total hn ha hu hd,←hz]
    exact sum_erase_add _ _ (mem_range.mpr (by omega : 0 < k))
  have hf' : ((free n H B a).card:ℝ) ≤ 1 := by exact_mod_cast free_few hn ha hf
  linarith only [hs,heq,hl,mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg (α:=ℝ) k)]


theorem explicit_bias {n H B a : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hf : ¬DoubleRep n) :
    ∃ j ∈ Icc 1 128, 512*signal n H B a j ≤ -((track n H B a).card:ℝ) := by
  by_cases hh : H < 512
  · have hl : B < 7 := by
      have h := (Nat.le_self_pow (by decide : 125 ≠ 0) B).trans hn.2.2.2.1
      by_contra! h'
      have hu := (Nat.pow_le_pow_left h' 125).trans hn.2.2.2.1
      have : 512 ≤ 7^125 := by decide
      omega
    apply signal_min (k:=16) (d:=16) hn ha (fits_short hn hh) (by decide) (by decide) hf
    rw [track_empty hl]
    have he : (18:ℝ) ≤ H := by exact_mod_cast hn.1
    push_cast;linarith
  · have hc : 512 ≤ (track n H B a).card := by
      rcases lt_or_ge B 7 with h|h
      · rw [track_empty h];omega
      · exact track_full h hn.2.2.2.1 n a
    have hc' : (512:ℝ) ≤ (track n H B a).card := by exact_mod_cast hc
    apply signal_min (k:=256) (d:=1) hn ha (fits_cap hn) (by decide) (by decide) hf
    push_cast;linarith

end
end A270706.Grid
#print axioms A270706.Grid.explicit_bias
