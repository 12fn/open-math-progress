import R6av
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd)
variable {T U : Finset ℕ} {l₁ l₂ : ℝ}

theorem single_panel (g : Setup n Z Y K L) (ht : Active n Z Y K L t)
    (hk : 1 ≤ k) (hl : k ≤ L) (ha : aim (unit (8*n+1)) (k*t)) :
    ∃ R, PanelT 1 n Z R (gain K L / 2) := by
  have hw := width_pos g.fine.1 g.posL
  have hp := active_pos g ht
  apply g.build ha (by positivity) (g.short hl)
  intro X hx hu hu'
  rw [← mul_add] at hu
  have he := (le_mul_of_one_le_left (add_pos hp hw).le (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans hu
  obtain ⟨B,hb,hs,hm⟩ := active_bin g ht he hx.1
  exact gain_bound g.posK g.fine hx.1 g.big (hx.le.trans g.big) g.posL hl hb hs hp.le hm g.cells hu hu'

theorem double_panel (g : Setup n Z Y K L) (ht : Active n Z Y K L t)
    (hu : Active n Z Y K L u) (ha : aim (unit (8*n+1)) (t+u)) :
    ∃ R, PanelT 1 n Z R (gain K L / 2) := by
  have hw := width_pos g.fine.1 g.posL
  have hp := active_pos g ht
  have hq := active_pos g hu
  have hl := g.short g.orderL
  rw [Nat.cast_ofNat] at hl
  apply g.build ha (by positivity) hl
  intro X hx hv hv'
  obtain ⟨B,hb,hs,hm⟩ := active_bin g ht (by linarith : t+width Z L ≤ Real.log X) hx.1
  obtain ⟨T,hb',hs',hm'⟩ := active_bin g hu (by linarith : u+width Z L ≤ Real.log X) hx.1
  have he := mixed g.posK g.fine hx.1 (hx.le.trans g.big) g.orderL hp.le hq.le hw.le
    (gauss_valid g.fine.1 X n) hb hs hb' hs' hm hm' g.cells hv hv'
  have hh : -cost Z K ≤ pred 1 n Z X - part (ps Z X) (gauss n) (Real.log X) :=
    (abs_le.mp (pred_error g.fine (hx.le.trans g.big) hx.1 g.big 1)).1
  linarith only [he,hh]

theorem tight_panels (g : Setup n Z Y K L) :
    (∃ R, PanelT 1 n Z R (gain K L / 2)) ∨ PanelT 2 n Y (root n) 0.008 := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have h₀ : 0 < unit (8*n+1) := by linarith only [g.min]
  have hh (t : ℝ) (ht : Active n Z Y K L t) : slot (unit (8*n+1)) t := by
    apply miss_slots (L:=L) h₀ (active_pos g ht) (ht.2.1.trans g.root)
    · unfold unit
      have hv := (RedLog.log_bound (by omega) g.small_scale).trans
        (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _))
      linarith only [hv]
    exact fun k hk hl ha => h (single_panel g ht hk hl ha)
  have hv : width Z L ≤ unit (8*n+1) := by
    have ht := g.short (show 1 ≤ L from g.posL)
    rw [Nat.cast_one,one_mul] at ht
    linarith only [ht,g.logs,h₀]
  obtain ⟨S,hS,hp⟩ := avoid h₀ hv hh (fun _ _ ht hu ha => h (double_panel g ht hu ha))
    (P:=ps Y (4*root n)) (fun p h => (mem_ps.mp h).2.2) g.min
  have hu := cool g.fine.1 g.order g.posL ((MainWeight.root_bound g.small).trans g.big) hp
  have hm := low_dec g.ready.fine.1 hS hu
  have hr : 0 < root n := Nat.le_sqrt.mpr (by have := g.small;omega)
  have hf : fits (8*n+1) (4*root n) := fits.log (by omega) (by positivity)
    (by linarith only [g.root,h₀])
  refine ⟨hr,?_⟩
  intro A i hi
  obtain ⟨h₂,h₃,h₄,h₅⟩ := MainWeight.ends g.small hi
  have ha := hf.le.trans g.small_scale
  exact ⟨hf.of_le h₂ h₃,hf.of_le h₄ h₅,by
    linarith only [two_near g.ready g.steady g.small_scale h₂ h₃ ha hm,
      two_near g.ready g.steady g.small_scale h₄ h₅ ha hm]⟩

end
end Tight

end A262954
