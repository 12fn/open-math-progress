import R4b
open OMA.S_oeis_a262954
namespace A262954

namespace MainWeight
open Finset Sift Bilinear Straight
open scoped Classical
noncomputable section
variable {p n a d k K j i H Z X Y m b L R : ℕ}

open SplitSieve (point res_pos)
open Bands (leftEnd rightEnd)
open DivSum (chi sigma)

theorem average_sum {f : ℕ → ℝ} {S : Finset ℕ} {g : ℕ → ℝ}
    (hn : 2 ≤ n) (h : ∀ Y, Y ≤ 4*root n → f Y = ∑ d ∈ S, if d ≤ Y then g d else 0) :
    average n L f = ∑ d ∈ S, panelWeight n L d * g d := by
  unfold average
  have he (k : ℕ) (hk : k ∈ range L) :
      f (leftEnd (root n) L k) + f (rightEnd (8*n+1) (root n) L k) =
      ∑ d ∈ S, ((if d ≤ leftEnd (root n) L k then (1:ℝ) else 0) +
       (if d ≤ rightEnd (8*n+1) (root n) L k then (1:ℝ) else 0))*g d := by
    obtain ⟨_,h₁,_,h₂⟩ := ends hn (mem_range.mp hk)
    rw [h _ h₁,h _ h₂,← sum_add_distrib]
    simp only [add_mul,ite_mul,one_mul,zero_mul]
  rw [sum_congr rfl he,sum_comm,sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_mul,panelWeight,average,div_mul_eq_mul_div]

theorem center_sum (hn : 2 ≤ n) (Z L : ℕ) :
    center n Z L = ∑ d ∈ roughSet Z (4*root n), panelWeight n L d * gauss n d := by
  apply average_sum hn
  intro Y hy
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  rw [mem_filter,mem_rough,mem_rough]
  grind

theorem actual_sum (hn : 2 ≤ n) (b L : ℕ) :
    actual n L b = ∑ d ∈ b.divisors, panelWeight n L d * (chi 1 d:ℝ) := by
  apply average_sum hn
  intro Y _
  rw [near,sum_filter]

theorem actual_error (hn : 2 ≤ n) (hl : 0 < L) (hb : 0 < b) (hb' : b ≤ 8*n+1)
    (hg : 2*L*(8*n+1-b) ≤ 8*n+1) (ho : b%8=1) :
    |actual n L b - (sigma 1 b:ℝ)/2| ≤ (b.divisors.card:ℝ)/(2*L) := by
  have hr : 0 < root n := Nat.le_sqrt.mpr (by omega)
  have he := (abs_sum_le_sum_abs ..).trans (Bands.paired_sum hr hl hb hb' hg ho)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at he
  rw [actual,average,show (sigma 1 b:ℝ)/2 = L*(sigma 1 b:ℝ)/(2*L) by field_simp,
    ← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*L)]
  exact div_le_div_of_nonneg_right he (by positivity)


def errorAt (n Z L i : ℕ) :=
  ∑ d ∈ roughSet Z (4*root n), panelWeight n L d * (chi 1 d:ℝ) *
    ((if d ∣ residual n i then (1:ℝ) else 0) - rootRatio n d)

theorem support (hn : 2 ≤ n) (hd : 4*root n < d) (L : ℕ) :
    panelWeight n L d = 0 := by
  unfold panelWeight average
  have hv (k : ℕ) (hk : k ∈ range L) :
      (if d ≤ leftEnd (root n) L k then (1:ℝ) else 0) +
      (if d ≤ rightEnd (8*n+1) (root n) L k then (1:ℝ) else 0) = 0 := by
    obtain ⟨_,h₁,_,h₂⟩ := ends hn (mem_range.mp hk)
    rw [if_neg (by omega),if_neg (by omega),add_zero]
  rw [sum_eq_zero hv,zero_div]

theorem error_eq (hn : 2 ≤ n) (hz : 1 < Z) (hi : Rough Z (residual n i)) (L : ℕ) :
    errorAt n Z L i = actual n L (residual n i) - center n Z L := by
  have he : {d ∈ roughSet Z (4*root n) | d ∣ residual n i} =
      {d ∈ (residual n i).divisors | d ≤ 4*root n} := by
    ext d
    simp only [mem_filter,mem_rough,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,(res_pos n i).ne'⟩,h.1.2.1⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (res_pos n i),h.2,
        rough_of_dvd hi h.1.1⟩,h.1.1⟩⟩
  rw [errorAt,actual_sum hn,center_sum hn]
  simp only [mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
  congr 1
  · rw [← sum_filter,he]
    exact sum_subset (filter_subset ..) fun d hd h =>
      by rw [support hn (lt_of_not_ge (fun ht => h (mem_filter.mpr ⟨hd,ht⟩))),zero_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [gauss_eq n (rough_odd hz (mem_rough.mp hd).2.2),rootRatio]
  ring


theorem size_of_gap (hz : 1 < Z) (hn : (4*(Z*H))^4 ≤ n) :
    (2*H)^4 ≤ n := by
  have ht := Nat.le_mul_of_pos_left H (lt_trans Nat.zero_lt_one hz)
  exact (Nat.pow_le_pow_left (by omega) 4).trans hn

theorem error_neg (hk : 0 < K) (hf : Fine K Z) (hn : (4*(Z*H))^4 ≤ n)
    (hu : 8*n+1 ≤ Z^K) (hi : i ∈ pool n H Z)
    (h₀ : sigma 1 (residual n i) = 0) :
    errorAt n Z (panels K) i ≤ -(7*margin K/8) := by
  have hz := hf.1
  have ht := size_of_gap hz hn
  have hn' : 2 ≤ n := by
    have hh : 0 < H := Nat.zero_lt_of_lt (pool_lt hi)
    exact (by omega : 2 ≤ 2*H).trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans ht)
  have hb : residual n i ≤ 8*n+1 := by unfold Sift.residual; omega
  have hc := rdiv_card hz (res_pos n i) (hb.trans hu)
  rw [Bands.pool_div ht hi] at hc
  have hl := panels_pos hk
  have hg := Bands.gap_size hn hf.2.2.2.2.2 (pool_lt hi)
  have he := actual_error hn' hl (res_pos n i) hb hg (by unfold Sift.residual; omega)
  rw [h₀,Int.cast_zero,zero_div,sub_zero] at he
  have hd : ((residual n i).divisors.card:ℝ)/(2*panels K) ≤ margin K/8 := by
    rw [div_le_iff₀ (by positivity)]
    have hh : ((residual n i).divisors.card:ℝ) ≤ 2^K := by exact_mod_cast hc
    linarith only [hh,panels_bound hk]
  rw [error_eq hn' hz (pool_rough ht hi)]
  linarith only [(le_abs_self _).trans (he.trans hd),center_ge hk hf hn' hu hl]

theorem miss_zero (hf : ¬GoalAt n) (hn : (2*H)^4 ≤ n) (hi : i < H)
    (h : ¬∃ y, P n (point n i) y) : sigma 1 (residual n i) = 0 := by
  obtain ⟨ht,ht'⟩ := phase_spec hn hi
  exact by_contra fun he => h (DivSum.second_present hf ht ht' he).1

end
end MainWeight


end A262954
