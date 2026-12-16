import MixLower
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}

theorem combine_bound (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hr : uniqueAt n (height n) r) (ht : r<height n)
    (hw : grid n ≤ W) (hj : 8*(2+4*N m)*W ≤ height n)
    (ha : length n+q*W ≤ height n) (hq : 2+4*N m+3≤q) (α β : ℝ) :
    ‖combine n m W q r α β‖ ≤ (|α|+|β|)*leak n m q := by
  unfold combine blend
  rw [Spectrum.smear_add,smear_mul,smear_mul]
  apply (norm_add_le ..).trans
  rw [_root_.norm_mul,_root_.norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sample_bound hn hs hr ht (Or.inl rfl) hw hj ha hq) (abs_nonneg α))
    (mul_le_mul_of_nonneg_left
    (sample_bound hn hs hr ht (Or.inr rfl) hw hj ha hq) (abs_nonneg β))

def Deficit (n W : ℕ) (α β u ε : ℝ) :=
    ∃ d ∈ transition (spanT n), ∃ a b, a<b ∧ b≤height n ∧
      (∑ i ∈ Ico a b, mix n W d α β i) < (↑(b-a:ℕ):ℝ)*u - ε

theorem deficit (hn : 40000000<n) (hf : ¬ GoalAt n) (hs : shallow n (2*spanT n))
    (hw : grid n ≤ W) (hj : 8*(2+4*N m)*W ≤ height n)
    (ha : length n+q*W ≤ height n) (hq : 2+4*N m+3≤q) (hu : 0≤u) (he : 0≤ε)
    (hc : (|α|+|β|)*leak n m q + (2+peak m)*ε < length n*u/108) :
    Deficit n W α β u ε := by
  obtain ⟨r,ht,hr⟩ := Wide.one hf (Wide.setup hn) (by have := Wide.height_pos hn;omega)
  by_contra hd
  unfold Deficit at hd
  push Not at hd
  have hh : longEnough n W α β u ε := by
    intro d h a b h₁ h₂
    rcases h₁.eq_or_lt with rfl|h₁
    · simpa using he
    rw [sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
    linarith only [hd d h a b h₁ h₂]
  have hx := (combine_lower hn ht hu he hh ((Wide.grid_pos n).trans hw) ha m).trans
    ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    (combine_bound hn hs hr ht hw hj ha hq α β)))
  linarith only [hx,hc]

end
end A262954.Window
