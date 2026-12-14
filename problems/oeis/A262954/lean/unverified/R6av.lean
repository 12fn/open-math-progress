import R6au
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

structure PanelT (c n Z R : ℕ) (h : ℝ) : Prop where
  pos : 0 < R
  spec : ∀ A i : ℕ, i < A →
    fits (8*n+1) (leftEnd R A i) ∧ fits (8*n+1) (rightEnd (8*n+1) R A i) ∧
    h ≤ pred c n Z (leftEnd R A i) + pred c n Z (rightEnd (8*n+1) R A i)

structure Setup (n Z Y K L : ℕ)  : Prop extends Stage n Z Y K L where
  logs : Real.log Z ≤ unit (8*n+1)
  min : 500000 ≤ unit (8*n+1)
  steady : stable Y L
  orderL : 2 ≤ L

theorem Setup.root (g : Setup n Z Y K L) :
    Real.log (4*MainWeight.root n:ℕ) ≤ 5300 * unit (8*n+1) := by
  have h₁ : 4 ≤ MainWeight.root n := Nat.le_sqrt.mpr (by have := g.small; omega)
  have h₂ : 0 < (MainWeight.root n:ℝ) := by exact_mod_cast (by omega : 0 < MainWeight.root n)
  have hv : (MainWeight.root n:ℝ)^2 ≤ ↑(8*n+1:ℕ) := by
    exact_mod_cast (show (MainWeight.root n)^2 ≤ 8*n+1 by rw [sq];exact Nat.sqrt_le _)
  have he := Real.log_le_log (by positivity) hv
  rw [Real.log_pow,Nat.cast_ofNat] at he
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) h₂.ne']
  have hm := g.min
  unfold unit at *
  linarith only [he,hm,Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem Setup.short (g : Setup n Z Y K L) (hk : k ≤ L) :
    k*width Z L ≤ Real.log Z / 4 := by
  have hl := g.posL
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ L)
    (width_pos g.fine.1 hl).le).trans
  unfold width
  exact le_of_eq (by field_simp)

theorem Setup.build (g : Setup n Z Y K L) (ha : aim (unit (8*n+1)) t)
    (hv : 0 ≤ v) (hv' : v ≤ Real.log Z / 4)
    (hb : ∀ X : ℕ, fits (8*n+1) X → t+v ≤ Real.log X → Real.log X ≤ t+Real.log Z →
      gain K L - cost Z K ≤ pred 1 n Z X) :
    ∃ R, PanelT 1 n Z R (gain K L / 2) := by
  obtain ⟨R,hr,hf,hl,hx⟩ := tight_exists g.log (by omega : 0 < 8*n+1) g.logs ha hv hv'
  refine ⟨R,hr,?_⟩
  intro A i hi
  obtain ⟨h₁,h₂⟩ := left_box hr hi
  have h₃ := right_fits (by omega) hr hf.le hl hi
  have h₄ := hf.of_le (hr.trans_le h₁) h₂
  have h₅ := hx _ h₁ h₂
  exact ⟨h₄,h₃,by linarith only [hb _ h₄ h₅.1 h₅.2,g.power,pos_one g.posK g.fine h₃.1 g.big (h₃.le.trans g.big)]⟩

def Active (n Z Y K L : ℕ) := Hot n Z Y (4*root n) K L

theorem active_pos (g : Setup n Z Y K L) (h : Active n Z Y K L t) : 0 < t :=
  (Real.log_pos (by exact_mod_cast g.ready.fine.1 : (1:ℝ) < Y)).trans_le h.1

theorem active_bin (g : Setup n Z Y K L) (h : Active n Z Y K L t)
    (hx : t + width Z L ≤ Real.log X) (hx' : 0 < X) :
    ∃ B ⊆ ps Z X, inCell B t (width Z L) ∧
      Joint.price K L ≤ ∑ p ∈ B, Joint.excess (gauss n) p := by
  obtain ⟨_,_,B,hb,hs,he⟩ := h
  refine ⟨B,?_,hs,he⟩
  intro p hp
  obtain ⟨hl,_,hpr⟩ := mem_ps.mp (hb hp)
  have hh := (Real.log_le_log_iff (by exact_mod_cast hpr.pos)
    (by exact_mod_cast hx')).mp ((hs _ hp).2.trans hx)
  exact mem_ps.mpr ⟨g.order.trans_lt hl,by exact_mod_cast hh,hpr⟩

end
end Tight

end A262954
