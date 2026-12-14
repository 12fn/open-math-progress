import R6bl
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

theorem band_aux (hz : 500000 ≤ z) (hl : 0 < l) (hb : l ≤ b)
    (hf : 1.5*(b-l)+0.001 ≤ 0.4*l) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z l b, Tight.rate p ≤ 0.4 := by
  have hz' : 0 < z := by linarith
  have he := interval_upper (P:=band P z l b) (by positivity : 0 ≤ l*z)
    (mul_le_mul_of_nonneg_right hb hz'.le) (by
      intro p h
      exact ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  apply le_of_mul_le_mul_right _ (mul_pos hl hz')
  linarith only [he,hz,mul_le_mul_of_nonneg_right hf hz'.le]

def allowed (P : Finset ℕ) (z : ℝ) :=
  band P z 2494 3012 ∪ band P z 4989 5302

theorem allow_rate (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ allowed P z, Tight.rate p ≤ 0.987 := by
  apply (union_rate ..).trans
  have h₁ := band_aux hz (by norm_num : (0:ℝ)<2494) (by norm_num : (2494:ℝ) ≤ 3012) (by norm_num) hp
  have h₂ := band_aux hz (by norm_num : (0:ℝ)<4989) (by norm_num : (4989:ℝ) ≤ 5302) (by norm_num) hp
  linarith only [h₁,h₂]

theorem missed (hz : 0 < z) (ht : 0 < t) (hu : t ≤ 5300*z)
    (hv : 10000*z ≤ L*t) (h : ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬zone z (k*t)) :
    (2494*z < t ∧ t < 3011*z) ∨ 4989*z < t := by
  let k := ⌈3010*z/t⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : k ≤ L := Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr (by linarith))
  have hi : 3010*z ≤ k*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hh : (k:ℝ) < 3010*z/t+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ ht,sub_mul,one_mul] at hh
  have he : 4990*z < k*t := lt_of_not_ge fun he => h k hk hk' ⟨hi,he⟩
  have hb : k < 3 := by
    by_contra! h₁
    have h₂ : (3:ℝ) ≤ k := by exact_mod_cast h₁
    nlinarith
  interval_cases k <;> norm_num at he hh
  · right;linarith
  · left;constructor <;> linarith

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
theorem second (g : Setup n Z Y K L) (f : Factor n Z p) :
    (∃ R, Test 1 n Z R (top n p) (gain K L / 2)) ∨ Test 2 n Y (root n) (8*n+1) 0.008 := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have h₀ : 0 < unit (8*n+1) := by linarith only [g.min]
  have hh (t : ℝ) (ht : Active n Z Y K L t) : (2494*unit (8*n+1) < t ∧ t < 3011*unit (8*n+1)) ∨ 4989*unit (8*n+1) < t := by
    apply missed (L:=L) h₀ (active_pos g ht) (ht.2.1.trans g.root)
    · unfold unit
      have hv := (RedLog.log_bound (by omega) g.small_scale).trans
        (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _))
      linarith only [hv]
    exact fun k hk hl ha => h (conditioned g f ht hk hl ha)
  have hv : width Z L ≤ unit (8*n+1) := by
    have ht := g.short (show 1 ≤ L from g.posL)
    rw [Nat.cast_one,one_mul] at ht
    linarith only [ht,g.logs,h₀]
  let S := allowed (ps Y (4*root n)) (unit (8*n+1))
  have hS := allow_rate (P:=ps Y (4*root n)) g.min (fun p h => (mem_ps.mp h).2.2)
  have hp : ∀ t, Active n Z Y K L t → ∀ p ∈ ps Y (4*root n), t ≤ Real.log p →
      Real.log p ≤ t+width Z L → p ∈ S := by
    intro t ht p hp hl hu
    simp only [S,allowed,mem_union,Tight.band,mem_filter,hp,true_and]
    rcases hh t ht with h|h
    · left;constructor <;> linarith
    right;constructor <;> linarith only [h,hl,hu,ht.2.1,g.root,hv,h₀]
  have hu := cool g.fine.1 g.order g.posL ((MainWeight.root_bound g.small).trans g.big) hp
  have hm := low_dec g.ready.fine.1 hS hu
  have hr : 0 < root n := Nat.le_sqrt.mpr (by have := g.small;omega)
  have hf : fits (8*n+1) (4*root n) := fits.log (by omega) (by positivity)
    (by linarith only [g.root,h₀])
  refine ⟨hr,?_⟩
  intro A i hi
  obtain ⟨h₂,h₃,h₄,h₅⟩ := MainWeight.ends g.small hi
  have ha := hf.le.trans g.small_scale
  exact ⟨h₂,h₃,h₄,h₅,by
    linarith only [two_near g.ready g.steady g.small_scale h₂ h₃ ha hm,
      two_near g.ready g.steady g.small_scale h₄ h₅ ha hm]⟩

end
end Divide

end A262954
