import TvSpan
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tv_dir {R P Q p q H J L : ℝ} (hr : 0<R) (hq : 0<Q) (hp : P≤Q)
    (hh : 0<H) (hu : H≤R) (hl : 0≤L) (ha : |H*(P/Q)-J|≤1/(R+1))
    (hb : |p*Q-P*q| ≤ 72*(P*L)) (hc : 0<q) (hd : q≤3*R^2) :
    |H*p-J*q|≤R*(72*L+3) := by
  have h1 : |H*(p*Q-P*q)/Q|≤R*(72*L) := by
    rw [abs_div,abs_of_pos hq,abs_mul,abs_of_pos hh,div_le_iff₀ hq]
    calc
      _ ≤ R*(72*(Q*L)) := by
        apply mul_le_mul hu _ (abs_nonneg _) hr.le
        exact hb.trans (by gcongr)
      _ = _ := by ring
  have h2 : |(H*(P/Q)-J)*q|≤3*R := by
    rw [abs_mul,abs_of_pos hc]
    apply (mul_le_mul ha hd hc.le (by positivity)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  have he : H*p-J*q=H*(p*Q-P*q)/Q+(H*(P/Q)-J)*q := by field_simp;ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

lemma tv_index {R k P Q D : ℕ} (hr : 4096≤R) (hd : 1≤D) (hu : R≤2^D)
    (f : TvBig R k P Q) :
    ∃ H : ℕ, 0<H ∧ H≤R ∧ ∃ J : ℤ, ∀ p q, TvBig R k p q → p≤P →
      |(H:ℤ)*p-J*q|≤↑(R*(1500*D):ℕ) := by
  obtain ⟨J,H,hH,hR,h⟩ := Real.exists_int_int_abs_mul_sub_le ((P:ℝ)/Q) (show 0<R by omega)
  refine ⟨H.toNat,by omega,by omega,J,?_⟩
  intro p q e he
  obtain ⟨_,_,_,_,h1⟩ := tv_big (by omega) rfl e
  have h2 := tv_det (by omega) rfl e f he
  have hl : 0≤4*Real.log (2*(R:ℝ)^4) := by
    have hz : 0<R^4 := by positivity
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1≤2*R^4)))
  have h3 := tv_dir (by positivity : (0:ℝ)<R) (by exact_mod_cast f.prime'.pos)
    (by exact_mod_cast f.ord.le) (by exact_mod_cast hH) (by exact_mod_cast hR)
    hl h h2 (by exact_mod_cast e.prime'.pos) (by exact_mod_cast h1)
  have h4 := Real.log_le_log (by positivity : (0:ℝ)<R) (by exact_mod_cast hu : (R:ℝ)≤2^D)
  rw [Real.log_pow] at h4
  have h5 : 72*(4*Real.log (2*(R:ℝ)^4))+3≤1500*D := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    push_cast
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), show (1:ℝ)≤D by exact_mod_cast hd]
  rw [Int.toNat_of_nonneg hH.le]
  exact_mod_cast h3.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg R))
