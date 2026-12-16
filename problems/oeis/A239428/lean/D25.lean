import D24
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A T : Finset ℕ} {N K Y m : ℕ}

theorem core_upper (s : Setup A N K Y)
    (ht : ∀ q ∈ T, 0 < q ∧ tax q ≤ 1/8)
    (hM : m = ∏ q ∈ T, q) (hv : Y^40*m ≤ N) :
    (7/8:ℝ)^T.card*(core A T).card*m*(factor K*log Y^2) ≤
      (support (core A T) m).card*(16*(N:ℝ)) := by
  have hw : Set.MapsTo (fun x => x%m) (core A T) (support (core A T) m) :=
    fun _ hx => mem_image_of_mem _ hx
  have hu : (core A T).card = ∑ r ∈ support (core A T) m, (bucket (core A T) m r).card :=
    card_eq_sum_card_fiberwise hw
  have hk := factor_pos K
  have hb (r) (_hr : r ∈ support (core A T) m) :
      (7/8:ℝ)^T.card*(bucket (core A T) m r).card*m*(factor K*log Y^2) ≤ 16*N := by
    refine le_trans ?_ (family_bound s T ht hM hv r)
    have hh : (bucket (core A T) m r).card ≤ (bucket A m r).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    gcongr
  have hc := sum_le_sum hb
  rw [← sum_mul,← sum_mul,← mul_sum,← Nat.cast_sum,← hu,sum_const,nsmul_eq_mul] at hc
  exact hc

theorem core_fraction (ht : (T:Set ℕ).Pairwise Nat.Coprime)
    (hb : ∀ q ∈ T, 4*(fat A T.card q).card ≤ 3*q) :
    ((support (core A T) (∏ q ∈ T,q)).card:ℝ) ≤ (3/4:ℝ)^T.card*(∏ q ∈ T,q:ℕ) := by
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast core_support A ht hb

theorem cap (s : Setup A N K Y) {c : ℝ} (hc : c*N ≤ A.card*log Y^2)
    (ht : ∀ q ∈ T, 0 < q ∧ tax q ≤ 1/8)
    (hk : 0 < T.card) (hv : Y^40*(∏ q ∈ T,q) ≤ N)
    (hp : (T:Set ℕ).Pairwise Nat.Coprime)
    (hb : ∀ q ∈ T, 4*(fat A T.card q).card ≤ 3*q) :
    c*factor K ≤ 32*(6/7:ℝ)^T.card := by
  let m := ∏ q ∈ T,q
  have hm : 0 < m := prod_pos fun q hq => (ht q hq).1
  have hY : 0 < Y := by have := s.hk;have := s.hy;omega
  have hn : 0 < N := (Nat.pow_pos hY).trans_le s.hn
  have hf := factor_pos K
  have hs : (A.card:ℝ) ≤ 2*(core A T).card := by
    exact_mod_cast core_mass hk (fun q hq => (ht q hq).1)
  have hi : c*N ≤ 2*(core A T).card*log Y^2 :=
    hc.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have h₁ := (core_upper s ht rfl hv).trans
    (mul_le_mul_of_nonneg_right (core_fraction hp hb) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (7/8:ℝ)^T.card*m*N by positivity)
  have he : (6/7:ℝ)^T.card * (7/8:ℝ)^T.card = (3/4:ℝ)^T.card := by
    rw [← mul_pow];norm_num
  unfold m
  rw [← he] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (7/8:ℝ)^T.card*(∏ q ∈ T,q:ℕ)*factor K by positivity)]

end A239428.Classes
