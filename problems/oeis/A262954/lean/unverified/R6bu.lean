import R6bt
open OMA.S_oeis_a262954
namespace A262954
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

def off (Z p X : ℕ) := (roughSet Z X).filter (fun d => p.Coprime d)
def on (Z p X : ℕ) := (roughSet Z X).filter (fun d => ¬ p.Coprime d)

theorem on_spec (f : Factor n Z p) (hd : d ∈ on Z p X) :
    d/p ∈ roughSet Z X ∧ d/p*p=d := by
  obtain ⟨hd,h⟩ := mem_filter.mp hd
  obtain ⟨h₁,h₂,h₃⟩ := mem_rough.mp hd
  have hv : p ∣ d := not_not.mp (mt f.prime.coprime_iff_not_dvd.mpr h)
  exact ⟨mem_rough.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hv) f.prime.pos,
    (Nat.div_le_self ..).trans h₂,rough_of_dvd h₃ (Nat.div_dvd_of_dvd hv)⟩,Nat.div_mul_cancel hv⟩

theorem Factor.lines (f : Factor n Z p) (hn : (2*H)^4 ≤ n)
    (hm : p^2 ∣ m) (hk : k < m) : (line H m k).card ≤ p := by
  have hl := f.cube hn
  rw [pow_succ] at hl
  have ht := Nat.mul_le_mul_right p (Nat.le_of_dvd (show 0 < m by omega) hm)
  have hc := (abs_le.mp (line_error H hk)).2
  have hp := f.prime.two_le
  have hv : H/(m:ℚ) ≤ (p:ℚ)/2 := by
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < m by omega)) (by norm_num)]
    exact_mod_cast (by rw [mul_comm p,mul_comm H];omega : H*2 ≤ p*m)
  have h : ((line H m k).card:ℚ) ≤ p := by
    linarith only [hc,hv,show (2:ℚ) ≤ p by exact_mod_cast hp]
  exact_mod_cast h

def mainOff (c n Z X p : ℕ) := ∑ d ∈ off Z p X, (Short.single c n d:ℚ)

theorem alg {a b c d e p : ℝ} (hd : 0 < d) (hp : 0 < p) (ha : a ≤ p) (hb : 0 ≤ b)
    (hc : b ≤ 4*c) (he : d*p=e) : a*(b/e) ≤ 4*(c/d) := by
  subst e
  field_simp
  exact (mul_le_mul_of_nonneg_right ha hb).trans (by linarith only [mul_le_mul_of_nonneg_left hc hp.le])

theorem model_one (f : Factor n Z p) (hg : Fine K Z) (hn : (2*H)^4 ≤ n)
    (hm : p^2 ∣ m) (hk : k < m) (hd : d ∈ on Z p X) :
    (line H m k).card*|cf 1 n d| ≤ 4*|gauss n (d/p)| := by
  have hv := (on_spec f hd).1
  have hw := (on_spec f hd).2
  rw [abs_cf 1 n (rough_odd hg.1 (mem_rough.mp (mem_filter.mp hd).1).2.2),
    abs_gauss n (rough_odd hg.1 (mem_rough.mp (mem_filter.mp hd).1).2.2),
    abs_gauss n (rough_odd hg.1 (mem_rough.mp hv).2.2)]
  have h₁ : ((line H m k).card:ℝ) ≤ p := by exact_mod_cast f.lines hn hm hk
  have h₂ : ((blocked n d).card:ℝ) ≤ 4*((blocked n (d/p)).card:ℝ) := by
    have h₃ := f.grow (mem_rough.mp hv).1
    rw [hw] at h₃
    exact_mod_cast h₃
  exact alg (by exact_mod_cast (mem_rough.mp hv).1) (by exact_mod_cast f.prime.pos)
    h₁ (Nat.cast_nonneg _) h₂ (by exact_mod_cast hw)

set_option maxHeartbeats 320000 in
theorem model_error (f : branch c n Z p) (hg : Fine K Z) (ht : 8*n+1 ≤ Z^K)
    (hx : X ≤ Z^K) (hn : (2*H)^4 ≤ n) (hm : p^2 ∣ m) (hk : k < m) :
    ((line H m k).card:ℚ) * |modelQ c n Z X - mainOff c n Z X p| ≤ 4*(cap K:ℚ) := by
  have he : modelQ c n Z X - mainOff c n Z X p =
      ∑ d ∈ on Z p X, (Short.single c n d:ℚ) :=
    sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (sum_filter_add_sum_filter_not (roughSet Z X) (fun d => p.Coprime d) (fun d => (Short.single c n d:ℚ))).symm)
  rw [he]
  rcases f with rfl|⟨rfl,f⟩
  · have he : on Z 1 X = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun d hd => (mem_filter.mp hd).2 (Nat.coprime_one_left d))
    rw [he,sum_empty,abs_zero,mul_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity))
  rw [mul_sum]
  have h : ∑ d ∈ on Z p X, ((line H m k).card:ℝ)*|cf 1 n d| ≤ 4*(cap K:ℝ) := by
    let S := (on Z p X).image (· / p)
    have hs : S ⊆ roughSet Z X := image_subset_iff.mpr fun _ hd => (on_spec f hd).1
    have he := (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => abs_nonneg (gauss n d))).trans
      (MainWeight.absolute_cap hg ht hx)
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
    unfold S
    rw [sum_image (by
      intro a ha b hb hab
      exact ((on_spec f ha).2.symm.trans (congrArg (· * p) hab)).trans (on_spec f hb).2),mul_sum]
    exact sum_le_sum fun _ hd => model_one f hg hn hm hk hd
  unfold cf at h
  exact_mod_cast h

end
end Divide

namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

def seen (c n Z X p i : ℕ) : ℚ :=
  ∑ d ∈ off Z p X, if point n i%d ∈ blocked n d then (chi c d:ℚ) else 0

theorem seen_eq (hn : (2*H)^4 ≤ n) (g : works n H p r) (hi : i ∈ line H (p^2) r)
    (Z X c : ℕ) : seen c n Z X p i =
    ∑ d ∈ (rdiv Z (quotient n p i)).filter (· ≤ X) with p.Coprime d, (chi c d:ℚ) := by
  have hh := (phase_spec hn (mem_range.mp (mem_filter.mp hi).1)).1
  have hp := g.eq hi
  have ht : quotient n p i ≠ 0 := by
    intro h
    rw [h,mul_zero] at hp
    exact (res_pos n i).ne hp
  rw [seen,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [off,mem_filter,rdiv,Nat.mem_divisors,mem_rough]
  constructor
  · rintro ⟨⟨⟨hd,hu,hr⟩,hc⟩,he⟩
    rw [block_iff hd hh,← hp] at he
    exact ⟨⟨⟨⟨(hc.symm.pow_right 2).dvd_of_dvd_mul_left he,ht⟩,hr⟩,hu⟩,hc⟩
  rintro ⟨⟨⟨⟨hd,_⟩,hr⟩,hu⟩,hc⟩
  have hh' := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero ht)
  refine ⟨⟨⟨hh',hu,hr⟩,hc⟩,(block_iff hh' hh).mpr ?_⟩
  rw [← hp]
  exact dvd_mul_of_dvd_right hd _

end
end Divide
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

def skip (c n Z X p i : ℕ) :=
  ∑ d ∈ (rdiv Z (quotient n p i)).filter (· ≤ X) with ¬p.Coprime d, (chi c d:ℚ)

theorem absent (f : Factor n Z p) (g : works n H p r) (hi : i ∈ line H (p^2) r)
    (hv : ¬ p^3 ∣ residual n i) (X c : ℕ) : skip c n Z X p i = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd,hc⟩ := mem_filter.mp hd
  have ht := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hp : p ∣ d := not_not.mp (mt f.prime.coprime_iff_not_dvd.mpr hc)
  exact (hv (by rw [← g.eq hi,pow_succ];exact Nat.mul_dvd_mul_left _ (hp.trans ht))).elim

theorem skip_le (hz : 1 < Z) (hn : 8*n+1 ≤ Z^K) (h : 0 < quotient n p i) (X c : ℕ) :
    |skip c n Z X p i| ≤ 2^K := by
  have hd := rdiv_card hz h ((q_le n p i).trans ((Nat.div_le_self ..).trans hn))
  apply le_trans (abs_sum_le_sum_abs ..)
  have he (m : ℕ) : |(chi c m:ℚ)| = 1 := by unfold DivSum.chi; split <;> norm_num
  simp only [he,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le _ _).trans ((card_filter_le _ _).trans hd)

end
end Divide

end A262954
