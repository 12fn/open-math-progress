import R6cd
open OMA.S_oeis_a262954
namespace A262954
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}
def piece (T : ℕ → Finset ℕ) (c n m r W A q d : ℕ) : ℂ :=
  ((DivSum.chi c d:ℂ)/d) * ∑ a ∈ blocked n d,
    ∑ h ∈ T d, component n m r W A q d a h

theorem apply_tone (T : ℕ → Finset ℕ) (c n m r W A q d : ℕ) :
    smear W A q (tone T c n m r d) 0 = piece T c n m r W A q d := by
  unfold tone piece
  rw [smear_mul,smear_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [smear_sum]
  exact sum_congr rfl fun h _ => smear_char _ _ _ _ _

theorem piece_le {B : ℝ} {T : ℕ → Finset ℕ}
    (ht : ∀ h ∈ T d, ‖kernel W A q (h/(d:ℝ))‖ ≤ B) (c n m r : ℕ) :
    ‖piece T c n m r W A q d‖ ≤ 1/(d:ℝ) * ((blocked n d).card * ((T d).card*B)) := by
  have he : ‖(DivSum.chi c d:ℂ)‖ = 1 := by unfold DivSum.chi; split <;> norm_num
  rw [piece,_root_.norm_mul,norm_div,he,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (norm_sum_le ..)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => ?_
  apply le_trans (norm_sum_le ..)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun h hh => ?_
  rw [component,_root_.norm_mul,e_norm,one_mul]
  exact ht _ hh

theorem high_piece (hw : 0 < W) (hd : 0 < d) (c n m r A q : ℕ) :
    ‖piece (highBand W) c n m r W A q d‖ ≤
      (blocked n d).card * ((A:ℝ)*(1/2)^q) := by
  have hn : (highBand W d).card ≤ d :=
    (card_le_card (show highBand W d ⊆ range d from sdiff_subset.trans
      (erase_subset ..))).trans (card_range _).le
  have ht (h : ℕ) (hh : h ∈ highBand W d) :=
    kernel_high hw hd (mem_sdiff.mp hh).1 (mem_sdiff.mp hh).2 A q
  apply le_trans (piece_le ht c n m r)
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : ((highBand W d).card:ℝ) ≤ d)
      (by positivity : (0:ℝ) ≤ A*(1/2)^q)) (Nat.cast_nonneg _)).trans_eq (by ring)


theorem high (hs : suitable Z m S) (ht : S ⊆ roughSet Z X)
    (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K)
    (hw : 0 < W) (c r A q : ℕ) :
    ‖smear W A q (play (highBand W) S c n m r) 0‖ ≤
      (X:ℝ)*cap K * (A*(1/2)^q) := by
  unfold play
  rw [smear_sum]
  simp_rw [apply_tone]
  apply le_trans ((norm_sum_le ..).trans (sum_le_sum fun d hd =>
    high_piece hw (hs.2 d hd).1 c n m r A q))
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hu : S ⊆ Bands.modSet Z 0 X := by
    intro d hd
    obtain ⟨hl,hu,hr⟩ := mem_rough.mp (ht hd)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,hr⟩
  exact_mod_cast (sum_le_sum_of_subset_of_nonneg hu
    (fun _ _ _ => Nat.zero_le _)).trans (count_roots hg hk hx)

theorem add (S : Finset ℕ) (W c n m r i : ℕ) :
    play nonzero S c n m r i = play (fun d => LowFreq.band d W) S c n m r i +
      play (highBand W) S c n m r i := by
  unfold play
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [tone,tone,tone,← mul_add,← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun a _ =>
    (by rw [add_comm,← sub_eq_iff_eq_add];exact (sum_sdiff_eq_sub (show LowFreq.band d W ⊆ nonzero d from filter_subset ..)).symm))

end
end Spectrum
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

theorem play_bound (hs : suitable Z m S) (ht : S ⊆ roughSet Z X)
    (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K) (hr : r < m)
    (hn : (2*H)^4 ≤ n) (hi : i < len m H r) (c : ℕ) :
    ‖play nonzero S c n m r i‖ ≤ 2*(cap K:ℝ) := by
  have hh := (len_spec hr).mp hi
  have hpos : 0 < Sift.residual n (r+m*i) := by unfold Sift.residual;omega
  let x := point n (r+m*i)
  have h₁ : S.filter (fun d => x%d ∈ blocked n d) ⊆ rdiv Z (Sift.residual n (r+m*i)) := by
    intro d hd
    obtain ⟨hd,hb⟩ := mem_filter.mp hd
    obtain ⟨hp,ho,_⟩ := hs.2 d hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Straight.block_iff hp (phase_spec hn hh).1).mp hb,
      hpos.ne'⟩,ho⟩
  have h₂ := (card_le_card h₁).trans ((rdiv_card hg.1 hpos
    ((RedLog.residual_le n (r+m*i)).trans hk)).trans (cap_lower K))
  unfold play
  rw [sum_congr rfl (fun d hd => tone_eq hs.1 (hs.2 d hd).2.2 (hs.2 d hd).2.1
    (hs.2 d hd).1 c n r i),sum_sub_distrib,← sum_filter,two_mul]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · apply (norm_sum_le ..).trans
    have he (d : ℕ) : ‖(DivSum.chi c d:ℂ)‖ = 1 := by unfold DivSum.chi;split <;> norm_num
    simp only [he,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h₂
  apply (norm_sum_le ..).trans
  apply le_trans _ (MainWeight.absolute_cap hg hk hx)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun d _ _ => abs_nonneg (Straight.gauss n d)))
  refine sum_le_sum fun d hd => ?_
  have hw := Joint.abs_cf c n (Straight.rough_odd hg.1 (hs.2 d hd).2.1)
  unfold Joint.cf at hw
  rw [← hw]
  simp

end
end Spectrum

end A262954
