import Reciprocal4
namespace FourSquareRefinement.Sieve
open Finset Real
variable {p q Y X : ℕ} [Fact p.Prime]

lemma sum_tail (hY : 2≤Y) (hX : Y≤top p) (h : ∀ q ∈ factors p, Y<q) :
    ∑ q ∈ factors p, (if p<2^32*q then 2*log q/q else 0) ≤ 53 := by
  let M := max Y (p/2^32)
  have hM : 2≤M := hY.trans (le_max_left _ _)
  have hm : M≤top p := by unfold M; unfold top at hX ⊢; omega
  rw [← sum_filter]
  have hs : ∀ q ∈ (factors p).filter (fun q => p<2^32*q),
      q.Prime ∧ IsSquare (-1:ZMod q) ∧ M<q ∧ q≤top p := by
    intro q hq
    obtain ⟨hf,h₁⟩ := mem_filter.mp hq
    obtain ⟨he,ht⟩ := factor_iff.mp hf
    exact ⟨he.1,he.2.1,by have := h q hf;unfold M; omega,ht⟩
  apply (Weight.split_interval hM hm hs).trans
  have h₀ : 0<(top p:ℝ) := by exact_mod_cast (show 0<top p by omega)
  have hx : (top p:ℝ)≤2^34*M := by
    exact_mod_cast (show top p≤2^34*M by unfold top M;omega)
  have h₁ : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hh := log_le_log h₀ hx
  rw [log_mul (by positivity) h₁.ne',log_pow] at hh
  norm_num at hh
  linarith only [hh,log_two_lt_d9]

lemma joint_one {A : ℝ} (hA : 0<A) (h : q ∈ factors p) (hle : A≤log q) :
    A*(2* #(joint p q)) ≤
    ((p:ℝ)*A*(49/20))*(2/(q:ℝ))+
    ((p:ℝ)*(11/20))*(if p<2^32*q then 2*log q/q else 0)+24*log q := by
  have hq := (factor_iff.mp h).1.1.pos
  split
  · have hb : (#(joint p q):ℝ) ≤ 3*(p:ℝ)/q+12 :=
      (show (#(joint p q):ℝ) ≤ #(gridChart p q) by
        exact_mod_cast card_le_card (show joint p q ⊆ gridChart p q from inter_subset_left)).trans
        (grid_size p hq)
    have he : 0≤(p:ℝ)/q := by positivity
    have hv := mul_le_mul_of_nonneg_left hb hA.le
    have hu := mul_le_mul_of_nonneg_left hle he
    linear_combination 2*hv + 11/10*hu + 24*hle
  rename_i hl
  have hb : (#(joint p q):ℝ) ≤ 49*(p:ℝ)/(20*q) :=
    (show (#(joint p q):ℝ) ≤ #(tileChart p q) by
      exact_mod_cast card_le_card (show joint p q ⊆ tileChart p q from inter_subset_right)).trans
      (tile_size p hq (le_of_not_gt hl))
  have hv := mul_le_mul_of_nonneg_left hb hA.le
  have ht := hA.le.trans hle
  linear_combination 2*hv + 24*ht


end FourSquareRefinement.Sieve
