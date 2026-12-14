import R6ad
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}

structure Panel (c n Z R : ℕ) (h : ℝ) : Prop where
  pos : 0 < R
  spec : ∀ A i : ℕ, i < A →
    inside (8*n+1) (leftEnd R A i) ∧ inside (8*n+1) (rightEnd (8*n+1) R A i) ∧
    h ≤ pred c n Z (leftEnd R A i) + pred c n Z (rightEnd (8*n+1) R A i)

structure Stage (n Z Y K L : ℕ) : Prop where
  small : 2 ≤ n
  log : 16 ≤ Real.log Z
  fit : 30*Real.log Z ≤ Real.log (8*n+1:ℕ)
  order : Z ≤ Y
  fine : Fine K Z
  ready : Ready Y L
  posK : 0 < K
  posL : 0 < L
  big : 8*n+1 ≤ Z^K
  small_scale : 8*n+1 ≤ Y^L
  cells : 24*4^L ≤ price K L * Z
  power : cost Z K ≤ gain K L / 2

theorem Stage.upper (g : Stage n Z Y K L) :
    3*Real.log (4*root n:ℕ) ≤ 2*Real.log (8*n+1:ℕ) :=
  root_log g.small (by linarith only [g.log,g.fit])

theorem second_panel (g : Stage n Z Y K L)
    (hm : mass n Y (4*root n) ≤ spare L) : Panel 2 n Y (root n) 1 := by
  have h₀ : 0 < root n := Nat.le_sqrt.mpr (by have := g.small;omega)
  have h₁ : inside (8*n+1) (4*root n) := inside.log (by omega) (by positivity)
    (by linarith only [g.upper,g.log,g.fit])
  refine ⟨h₀,?_⟩
  intro A i hi
  obtain ⟨h₂,h₃,h₄,h₅⟩ := MainWeight.ends g.small hi
  have ha := h₁.le.trans g.small_scale
  exact ⟨h₁.of_le h₂ h₃,h₁.of_le h₄ h₅,by
    linarith only [min_two g.ready g.small_scale h₂ h₃ ha hm,
      min_two g.ready g.small_scale h₄ h₅ ha hm]⟩

theorem first_panel (g : Stage n Z Y K L) (hm : spare L < mass n Y (4*root n)) :
    ∃ R, Panel 1 n Z R (gain K L / 2) := by
  have hz := g.fine.1
  have h₁ := (MainWeight.root_bound g.small).trans g.big
  obtain ⟨B,hb,t,ht,ht',hs,he⟩ := choose_cell hz g.order g.posL h₁ hm
  have hp := (Real.log_pos (by exact_mod_cast g.ready.fine.1 : (1:ℝ) < Y)).trans_le ht
  have hu := (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 3)).trans g.upper
  have hv := (RedLog.log_bound (by omega) g.small_scale).trans
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  obtain ⟨k,R,hk,hl,hr,hb',hh,hx⟩ :=
    window_exists g.log (show 0 < 8*n+1 by omega) g.fit g.posL hp hu hv
  refine ⟨R,hr,?_⟩
  intro A i hi
  have hr' := right_inside (by omega) hr hb'.le hh hi
  obtain ⟨ha,hu'⟩ := left_box hr hi
  have hp' := hb'.of_le (hr.trans_le ha) hu'
  obtain ⟨hc,hd⟩ := hx _ ha hu'
  have hs' : B ⊆ ps Z (leftEnd R A i) := by
    intro p h
    obtain ⟨hl',_,hpr⟩ := mem_ps.mp (hb h)
    have hle := (hs _ h).2.trans ((le_mul_of_one_le_left
      (add_pos hp (width_pos hz g.posL)).le (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans hc)
    have hh' := (Real.log_le_log_iff (by exact_mod_cast hpr.pos)
      (by exact_mod_cast hp'.1)).mp hle
    exact mem_ps.mpr ⟨g.order.trans_lt hl',by exact_mod_cast hh',hpr⟩
  have he' := gain_bound g.posK g.fine hp'.1 g.big (hp'.le.trans g.big) g.posL hl
    hs' hs hp.le he g.cells hc hd
  exact ⟨hp',hr',by
    linarith only [he',g.power,pos_one g.posK g.fine hr'.1 g.big (hr'.le.trans g.big)]⟩

theorem alternative (g : Stage n Z Y K L) :
    (∃ R, Panel 1 n Z R (gain K L / 2)) ∨ Panel 2 n Y (root n) 1 :=
  (lt_or_ge (spare L) (mass n Y (4*root n))).imp (first_panel g) (second_panel g)

end
end Joint

end A262954
