import TotalThin
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

def gap (n x : ℕ) := (↑(8*n+1:ℕ) - ↑(8*x^4:ℕ) : ℤ).natAbs

theorem gap_odd (n x : ℕ) : gap n x % 2 = 1 := by unfold gap;omega
theorem gap_pos (n x : ℕ) : 0<gap n x := by have := gap_odd n x; omega

theorem gap_fits (hy : 8*n+1≤U^4) (hx : x<U) : gap n x ≤ (2*U)^4 := by
  have := Nat.pow_le_pow_left hx.le 4
  rw [gap,mul_pow]
  omega

theorem gap_dvd : d ∣ gap n x ↔ 8*x^4 ≡ 8*n+1 [MOD d] := by
  rw [gap,← Int.natCast_dvd,Nat.modEq_iff_dvd]

def snap (n X x : ℕ) := ∑ d ∈ roughSet 2 X,
  if 8*x^4 ≡ 8*n+1 [MOD d] then LogBound.tau d else 0

theorem snap_eq (n X x : ℕ) : snap n X x = thinCost (gap n x) X := by
  rw [snap,← sum_filter,thinCost]
  congr 1
  ext d
  rw [short_mem,mem_filter,Wide.odd_mem,← gap_dvd]
  have hp := gap_pos n x
  exact ⟨fun ⟨⟨_,hl,_⟩,h⟩ => ⟨h,hp.ne',hl⟩,fun ⟨h,_,hl⟩ =>
    ⟨⟨Nat.pos_of_dvd_of_pos h hp,hl,odd_dvd (gap_odd n x) h⟩,h⟩⟩

theorem snap_nn (n X x : ℕ) : 0 ≤ snap n X x :=
  sum_nonneg (fun _ _ => by split;exact LogBound.tau_pos _;exact le_rfl)

theorem snap_sum (hl : X≤U) (n : ℕ) :
    ∑ x ∈ range U, snap n X x ≤ 2*U*rootLight n X := by
  rw [rootLight,mul_sum]
  unfold snap
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hh,_⟩ := Wide.odd_mem.mp hd
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hr : (d:ℝ)*(Local.rootsOn (range U) n d).card ≤ 2*U*(blocked n d).card :=
    by exact_mod_cast Moment.class_total hp (hh.trans hl) n
  rw [toll,← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hr (LogBound.tau_pos d) using 1 <;>
    (try unfold Local.rootsOn) <;> ring

def tally (n X U : ℕ) :=
  ∑ d ∈ roughSet 2 X, ((Local.rootsOn (range U) n d).card:ℝ)

theorem tally_eq (n X U : ℕ) : tally n X U =
    ∑ x ∈ range U, ((shorts (gap n x) X).card:ℝ) := by
  have he (x : ℕ) : shorts (gap n x) X =
      {d ∈ roughSet 2 X | 8*x^4 ≡ 8*n+1 [MOD d]} := by
    ext d
    rw [short_mem,mem_filter,Wide.odd_mem,← gap_dvd]
    have hp := gap_pos n x
    exact ⟨fun ⟨h,_,hl⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hp,hl,odd_dvd (gap_odd n x) h⟩,h⟩,
      fun ⟨⟨_,hl,_⟩,h⟩ => ⟨h,hp.ne',hl⟩⟩
  unfold tally Local.rootsOn
  simp_rw [he,← sum_boole]
  rw [sum_comm]

theorem short_count (hm : 0 < m) (X : ℕ) :
    ((shorts m X).card:ℝ) ≤ thinCost m X := by
  calc
    _ = ∑ _ ∈ shorts m X, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have hp := Nat.pos_of_dvd_of_pos (short_mem.mp hd).1 hm
      unfold LogBound.tau
      exact_mod_cast (show 1≤d.divisors.card from card_pos.mpr
        ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩⟩)

theorem tally_bound (hy : 8*n+1≤U^4) (X : ℕ) :
    tally n X U ≤ 4*42^11*U*rootLight n X := by
  rw [tally_eq]
  let C := min X (2*U)
  have hp : 1<2*U := by
    have h : 0<U := Nat.pos_of_ne_zero (by intro he;subst U;simp at hy)
    omega
  have hc : ∀ x ∈ range U, ((shorts (gap n x) X).card:ℝ) ≤ 42^11*snap n C x := by
    intro x hx
    rw [snap_eq]
    rcases le_total X (2*U) with h|h
    · rw [show C=X from min_eq_left h]
      apply (short_count (gap_pos n x) X).trans
      exact le_mul_of_one_le_left (sum_nonneg fun _ _ => LogBound.tau_pos _) (by norm_num)
    rw [show C=2*U from min_eq_right h]
    apply le_trans _ (thin_control (gap_pos n x) hp (gap_fits hy (mem_range.mp hx)))
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  apply (sum_le_sum hc).trans
  rw [← mul_sum]
  have hh := (sum_le_sum_of_subset_of_nonneg (range_mono (show U≤2*U by omega))
    (fun i _ _ => snap_nn n C i)).trans (snap_sum (min_le_right X (2*U)) n)
  have ht := light_mono (min_le_left X (2*U)) n
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (by norm_num : (0:ℝ)≤42^11)).trans
  push_cast;exact le_of_eq (by ring)

end
end A262954.Window
