import R61
namespace A239428.Grid
open Triple (order order_tends)
open Finset Filter
open scoped Classical

theorem impossible {A : ℝ} {N k h T : ℕ} (ha : 0 < A) (hh : 0 < h)
    (hk : 320*A*(k:ℝ)^2 ≤ (h:ℝ)^3)
    (hl : (h:ℝ)^2*N < 16*A*(k:ℝ)^2*T) (hu : T*h ≤ 20*N) : False := by
  have hu' : (T:ℝ)*h ≤ 20*N := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) N),
    mul_lt_mul_of_pos_right hl (by positivity : (0:ℝ)<h),
    mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ A*(k:ℝ)^2)]

theorem no_frame {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h^4 ≤ (order N)^3 →
      320*A*(order N:ℝ)^2 ≤ (h:ℝ)^3 →
      ∀ L R : Finset ℕ, L.card = h → R.card = h → ¬ Frame A N L R := by
  filter_upwards [row_bound ha,small_bill ha,order_tends.eventually
    (eventually_ge_atTop 1600)] with N hr hb hk
  intro h hh hh' hs L R hl hv hf
  have he (i) (hi : i ∈ L ×ˢ R) :
      (N:ℝ) < 16*A*(order N:ℝ)^2*free N h L R R i := by
    have ht := hr h hh' L R hf hv i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2
    have hu := mul_le_mul_of_nonneg_left (row_bill (T := R) hk (fun _ hi => small_cell hf hi) hl hv hi)
      (by positivity : 0 ≤ A*(order N:ℝ)^2)
    linarith only [ht,hu,hb h hh']
  have ht := sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_product,hl,hv];positivity
    : 0 < (L ×ˢ R).card)) he
  rw [sum_const,nsmul_eq_mul,card_product,hl,hv,Nat.cast_mul,← sq,← mul_sum,
    ← Nat.cast_sum] at ht
  exact impossible ha hh hs ht
    (free_bound hf ((Ramp.radius hh').trans (Nat.log_le_self _ _)))
end A239428.Grid
#print axioms A239428.Grid.no_frame
