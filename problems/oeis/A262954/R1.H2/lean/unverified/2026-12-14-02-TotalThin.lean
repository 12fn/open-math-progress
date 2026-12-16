import LogRev
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

theorem sigma_le (c m : ℕ) : sigma c m ≤ (m.divisors.card:ℤ) := by
  have h : sigma c m ≤ ∑ _ ∈ m.divisors, (1:ℤ) := by
    refine sum_le_sum fun i _ => ?_
    unfold chi;split <;> norm_num
  simpa using h

theorem row_cap (hx : x^4<n) :
    ((atX n x).ncard:ℝ) ≤ LogBound.tau (res n x) := by
  have h : ((atX n x).ncard:ℤ) ≤ (res n x).divisors.card := by
    linarith only [atX_upper hx,sigma_le 1 (res n x),sigma_le 2 (res n x)]
  unfold LogBound.tau
  exact_mod_cast h

theorem thin_form (hx : x^4<n) (Y : ℕ) :
    thinCost (res n x) Y = ∑ d ∈ roughSet 2 Y,
      if 8*x^4 ≡ 8*n+1 [MOD d] then LogBound.tau d else 0 := by
  rw [thinCost,← sum_filter]
  congr 1
  ext d
  have hv : 8*x^4 ≡ 8*n+1 [MOD d] ↔ d ∣ res n x := by
    rw [Nat.modEq_iff_dvd' (by omega),show res n x=8*n+1-8*x^4 by unfold res; omega]
  rw [short_mem,mem_filter,Wide.odd_mem,hv]
  have hp : 0<res n x := by unfold res;omega
  refine ⟨fun ⟨h,_,hl⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hp,hl,odd_dvd ?_ h⟩,h⟩,
    fun ⟨⟨_,hl,_⟩,h⟩ => ⟨h,hp.ne',hl⟩⟩
  unfold res;omega

theorem thin_sum (hy : 8*n+1≤Y^4) :
    ∑ x ∈ Twist.indices n, thinCost (res n x) Y ≤ 2*Y*rootLight n Y := by
  rw [sum_congr rfl (fun x hx => thin_form (Twist.index_iff.mp hx) Y),sum_comm,rootLight,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hh,_⟩ := Wide.odd_mem.mp hd
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hs : Twist.indices n ⊆ range Y := by
    intro x hx
    have := Twist.index_iff.mp hx
    apply mem_range.mpr
    by_contra! hl
    have := Nat.pow_le_pow_left hl 4
    omega
  have he := (Nat.mul_le_mul_left d
    (card_le_card (filter_subset_filter (fun x => 8*x^4 ≡ 8*n+1 [MOD d]) hs))).trans
    (Moment.class_total hp hh n)
  have hr : (d:ℝ)*(Local.rootsOn (Twist.indices n) n d).card ≤ 2*Y*(blocked n d).card :=
    by exact_mod_cast he
  rw [toll,← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hr (LogBound.tau_pos d) using 1 <;>
    (try unfold Local.rootsOn) <;> ring

def supply (n Y : ℕ) : ℝ := 2*42^11*Y*(har Y)^8*(4*(Nat.log 2 (Spectrum.bits n):ℝ)+54)^14

theorem total_tau (hy : 8*n+1≤Y^4) (hp : 1<Y) (hw : shallow n Y) :
    ∑ x ∈ Twist.indices n, LogBound.tau (res n x) ≤ supply n Y := by
  calc
    _ ≤ ∑ x ∈ Twist.indices n, 42^11*thinCost (res n x) Y :=
      sum_le_sum fun x hx => thin_control (by unfold res;omega) hp (by unfold res;omega)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (thin_sum hy) (by norm_num : (0:ℝ)≤42^11)).trans
      have he := (light_bound hw).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (rev_nn _) (rev_bound n) 14) (by positivity))
      unfold supply
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
        (by positivity : (0:ℝ)≤2*Y)) (by norm_num : (0:ℝ)≤42^11)).trans_eq (by ring)

theorem a_bound (hy : 8*n+1≤Y^4) (hp : 1<Y) (hw : shallow n Y) :
    (OMA.S_oeis_a262954.a n:ℝ) ≤ supply n Y := by
  rw [← Twist.atX_sum, Nat.cast_sum]
  exact (sum_le_sum fun _ hx => row_cap (Twist.index_iff.mp hx)).trans (total_tau hy hp hw)

end
end A262954.Window
