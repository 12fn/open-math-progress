import R4j
open OMA.S_oeis_a262954
namespace A262954

namespace LowFreq
open Finset Sift Bilinear MainWeight Wave
open Bands (window predict signed modSet)
open scoped Classical ComplexConjugate
noncomputable section
variable {n i j k d a h m r b p s K L A W H Z X Y q : ℕ}
variable {f g : ℕ → ℂ} {B : ℝ}

def component (n m r W A q d a h : ℕ) : ℂ :=
  e (-(offset n m r d a:ℝ)*(h/(d:ℝ))) * kernel W A q (h/(d:ℝ))

def blockSum (T : ℕ → Finset ℕ) (n m r W A q d : ℕ) : ℂ :=
  ((DivSum.chi 1 d:ℂ)/d) * ∑ a ∈ blocked n d,
    ∑ h ∈ T d, component n m r W A q d a h

def waves (T : ℕ → Finset ℕ) (n m r Z X Y W A q : ℕ) : ℂ :=
  ∑ d ∈ modSet Z X Y, blockSum T n m r W A q d

def low (n m r Z X Y W A q : ℕ) := waves (fun d => band d W) n m r Z X Y W A q

theorem apply_packet (n m r W A q d : ℕ) :
    smear W A q (packet n m r d) 0 = blockSum nonzero n m r W A q d := by
  unfold packet blockSum
  rw [smear_mul,smear_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [smear_sum]
  exact sum_congr rfl fun h _ => smear_char _ _ _ _ _

theorem apply_signal (n m r Z X Y W A q : ℕ) :
    smear W A q (signal n m r Z X Y) 0 = waves nonzero n m r Z X Y W A q := by
  unfold signal waves
  rw [smear_sum]
  exact sum_congr rfl fun d _ => apply_packet .. 

def highBand (W d : ℕ) := nonzero d \ band d W

theorem high_identity (n m r Z X Y W A q : ℕ) :
    smear W A q (signal n m r Z X Y) 0 - low n m r Z X Y W A q =
      waves (highBand W) n m r Z X Y W A q := by
  rw [apply_signal,low,waves,waves,waves,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [blockSum,blockSum,blockSum,← mul_sub,← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun a _ =>
    (sum_sdiff_eq_sub (show band d W ⊆ nonzero d from filter_subset ..)).symm)


theorem block_le {T : ℕ → Finset ℕ}
    (ht : ∀ h ∈ T d, ‖kernel W A q (h/(d:ℝ))‖ ≤ B) (n m r : ℕ) :
    ‖blockSum T n m r W A q d‖ ≤ 1/(d:ℝ) * ((blocked n d).card * ((T d).card*B)) := by
  have he : ‖(DivSum.chi 1 d:ℂ)‖ = 1 := by unfold DivSum.chi; split <;> norm_num
  rw [blockSum,_root_.norm_mul,norm_div,he,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (norm_sum_le ..)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => ?_
  apply le_trans (norm_sum_le ..)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun h hh => ?_
  rw [component,_root_.norm_mul,e_norm,one_mul]
  exact ht _ hh

theorem high_block (hw : 0 < W) (hd : 0 < d) (n m r A q : ℕ) :
    ‖blockSum (highBand W) n m r W A q d‖ ≤
      (blocked n d).card * ((A:ℝ)*(1/2)^q) := by
  have hn : (highBand W d).card ≤ d :=
    (card_le_card (show highBand W d ⊆ range d from sdiff_subset.trans
      (erase_subset ..))).trans (card_range _).le
  have ht (h : ℕ) (hh : h ∈ highBand W d) :=
    kernel_high hw hd (mem_sdiff.mp hh).1 (mem_sdiff.mp hh).2 A q
  apply le_trans (block_le ht n m r)
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : ((highBand W d).card:ℝ) ≤ d)
      (by positivity : (0:ℝ) ≤ A*(1/2)^q)) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem high_error (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hy : Y ≤ Z^K)
    (hw : 0 < W) (m r X A q : ℕ) :
    ‖smear W A q (signal n m r Z X Y) 0 - low n m r Z X Y W A q‖ ≤
      (Y:ℝ)*cap K * (A*(1/2)^q) := by
  rw [high_identity,waves]
  apply le_trans ((norm_sum_le ..).trans (sum_le_sum fun d hd =>
    high_block hw (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hd).1).1) n m r A q))
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs : modSet Z X Y ⊆ modSet Z 0 Y := by
    intro d hd
    obtain ⟨hd,hr⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hl,hu⟩,hr⟩
  exact_mod_cast (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Nat.zero_le _)).trans (count_roots hg hk hy)

end
end LowFreq


end A262954
