import Fifth
namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem model_one (f : Factor n Z p) (hg : Fine K Z) (hsz : (4*(Z*H))^4 ≤ n)
    (hm : p^2 ∣ m) (hk : k < m) (hd : d ∈ on Z p X) :
    (line H m k).card*|cf 1 n d| ≤ 4*(p:ℝ)^2*|gauss n (d/p)| := by
  have hv := (on_spec f hd).1
  have hw := (on_spec f hd).2
  rw [abs_cf 1 n (rough_odd hg.1 (mem_rough.mp (mem_filter.mp hd).1).2.2),
    abs_gauss n (rough_odd hg.1 (mem_rough.mp (mem_filter.mp hd).1).2.2),
    abs_gauss n (rough_odd hg.1 (mem_rough.mp hv).2.2)]
  have h₁ : ((line H m k).card:ℝ) ≤ (p:ℝ)^3 := by exact_mod_cast f.lines hg.1 hsz hm hk
  have h₂ : ((blocked n d).card:ℝ) ≤ 4*((blocked n (d/p)).card:ℝ) := by
    have h₃ := f.grow (mem_rough.mp hv).1
    rw [hw] at h₃
    exact_mod_cast h₃
  have ht : (0:ℝ) < p := by exact_mod_cast f.prime.pos
  let a : ℝ := (line H m k).card
  have hl : a/(p:ℝ)^2 ≤ p := by
    rw [div_le_iff₀ (by positivity)]
    simpa [pow_succ',a] using h₁
  have h := alg (d:=↑(d/p:ℕ)) (e:=↑d) (by exact_mod_cast (mem_rough.mp hv).1) ht hl
    (Nat.cast_nonneg _) h₂ (by exact_mod_cast hw)
  apply le_trans (le_of_eq (show a * (((blocked n d).card:ℝ) / d) =
       ((p:ℝ)^2) * ((a/(p:ℝ)^2) * ((blocked n d).card / (d:ℝ))) by field_simp))
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 500000 in
theorem model_error (f : branch c n Z p) (hg : Fine K Z) (ht : 8*n+1 ≤ Z^K)
    (hx : X ≤ Z^K) (hsz : (4*(Z*H))^4 ≤ n) (hm : p^2 ∣ m) (hk : k < m) :
    ((line H m k).card:ℚ) * |modelQ c n Z X - mainOff c n Z X p| ≤ 4*(p:ℚ)^2*(cap K:ℚ) := by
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
  have hpos : (0:ℝ) ≤ 4*(p:ℝ)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have h : ∑ d ∈ on Z p X, ((line H m k).card:ℝ)*|cf 1 n d| ≤ 4*(p:ℝ)^2*(cap K:ℝ) := by
    let S := (on Z p X).image (· / p)
    have hs : S ⊆ roughSet Z X := image_subset_iff.mpr fun _ hd => (on_spec f hd).1
    have he := (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => abs_nonneg (gauss n d))).trans
      (MainWeight.absolute_cap hg ht hx)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hpos)
    unfold S
    rw [sum_image (by
      intro a ha b hb hab
      exact ((on_spec f ha).2.symm.trans (congrArg (· * p) hab)).trans (on_spec f hb).2),mul_sum]
    exact sum_le_sum fun _ hd => model_one f hg hsz hm hk hd
  unfold cf at h
  exact_mod_cast h

end
end A262954.LongLine
