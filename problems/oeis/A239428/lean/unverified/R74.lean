import R73
namespace A239428.Near
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

noncomputable def restricted (A : ℝ) (B N j : ℕ) :=
  (Ioc N (2*N)).filter fun t => major A N t ∧
    (ordered (t-j+1)).card ≤ B*(ends t).card

theorem too_small {N h k B T : ℕ} {A : ℝ}
    (ha : 0 < A) (hh : 2 ≤ h)
    (hr : 60*A*(↑(16*B+2:ℕ):ℝ)^2*(k:ℝ)^2 ≤ (h:ℝ)^3)
    (ht : (h:ℝ)^2 * N < A*(k:ℝ)^2*T)
    (hu : T*(h/2) ≤ 20*N*(16*B+2)^2) : False := by
  have hv : (T:ℝ)*h ≤ 60*N*(↑(16*B+2:ℕ):ℝ)^2 := by
    exact_mod_cast (show T*h ≤ 60*N*(16*B+2)^2 by
      linarith only [hu,Nat.mul_le_mul_left T (show h ≤ 3*(h/2) by omega)])
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ A*(k:ℝ)^2),
    mul_lt_mul_of_pos_right ht (by positivity : (0:ℝ) < h),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) N)]

theorem no_grid {A : ℝ} (ha : 0 < A) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 2 ≤ h → h^4 ≤ (order N)^3 →
      60*A*(↑(16*B+2:ℕ):ℝ)^2*(order N:ℝ)^2 ≤ (h:ℝ)^3 →
      ∀ j ≤ h/2, ∀ L R : Finset ℕ, L.card = h → R.card = h →
      (∀ l ∈ L, ∀ r ∈ R, l+r ∈ restricted A B N j) → False := by
  filter_upwards [retained ha] with N hs
  intro h hh hh' hr j hj L R hl hv hR
  have aux (i) (hi : i ∈ L ×ˢ R) :=
    mem_filter.mp (hR i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2)
  have hf : fits N L R := fun i hi => mem_Ioc.mp (aux i hi).1
  have hp := mass_lower (fun i hi => hs h hh' L R hf hl hv i hi (aux i hi).2.1)
  have hu := concentration (B := B) (j := j) (w := h/2) hf (by omega)
    ((radius hh').trans (Nat.log_le_self _ _)) (by omega) hp (fun i hi => (aux i hi).2.2)
  have ht := sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_product,hl,hv];positivity
    : 0 < (L ×ˢ R).card)) (fun i hi => (aux i hi).2.1)
  rw [sum_const,nsmul_eq_mul,card_product,hl,hv,Nat.cast_mul,← sq,← mul_sum,
    ← Nat.cast_sum] at ht
  exact too_small ha hh hr ht hu
end A239428.Near
