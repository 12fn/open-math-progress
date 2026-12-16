import Hcuts
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def logScale (R : ℕ) := Real.log (Real.log (sizeR R))

lemma le_logScale (R : ℕ) : (R:ℝ) ≤ logScale R := by
  unfold logScale
  linarith [loglog_range R,Nat.cast_nonneg (α:=ℝ) R]

lemma mean_uniform {D ε : ℝ} (hd : 0 < D) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ m, 0 < m → Supported R m →
      radLog R m ≤ D * R * Real.log R →
      meanGcd (sizeR R) m ≤ (1+ε) * logScale R * Real.log R := by
  obtain ⟨A,hA,ha⟩ := ap_mass_exists
  let δ := ε / (10*A+10)
  have hδ : 0 < δ := by unfold δ; positivity
  have hE : ε = δ * (10*A+10) := (div_mul_cancel₀ ε (by positivity : 10*A+10 ≠ 0)).symm
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha,cut_shares hδ,log_size_top.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop ((4+2*A*D)/δ+1)),eventually_ge_atTop 2]
    with R h hcuts hx hr hR m hm hs hm'
  obtain ⟨Q,T,hq,ht,hQ,hT,h1,h2,h3⟩ := hcuts
  change (4+2*A*D)/δ+1 ≤ Real.log R at hr
  have hr1 : 1 ≤ Real.log R := by have : 0 < (4+2*A*D)/δ := (by positivity); linarith
  have hr2 : 4+2*A*D ≤ δ*Real.log R := by
    have := (div_le_iff₀ hδ).mp (show (4+2*A*D)/δ ≤ Real.log R by linarith); linarith
  have h0 : 0 ≤ A*R := by positivity
  have h4 := main_split h0 h hR hm hs
  have h5 := beyond_price h0 hd.le h (by omega : 0 < T) hT hm'
  have h6 := mid_price h0 h (hq.trans ht)
  have h7 := small_price (X:=sizeR R) hx hq hQ hr1
  have hl := le_logScale R
  have hn := mul_le_mul_of_nonneg_left h1 ((Nat.cast_nonneg _).trans hl)
  change _ ≤ logScale R * _ + _ at h7
  have h8 : (1+δ)*logScale R*Real.log R+(4*A+1)*δ*R*Real.log R ≤
      (1+ε)*logScale R*Real.log R := by
    rw [hE]
    have h9 := mul_le_mul_of_nonneg_right hl
      (show 0 ≤ (4*A+1)*δ*Real.log R by have h0 : 0 ≤ Real.log R := (by linarith); positivity)
    have hx0 : 0 ≤ logScale R := (Nat.cast_nonneg _).trans hl
    have hy0 : 0 ≤ Real.log R := by linarith
    linarith only [h9,show 0 ≤ (6*A+8)*δ*logScale R*Real.log R by positivity]
  refine le_trans ?_ h8
  linarith only [h4,h5,h6,h7,hn,mul_le_mul_of_nonneg_right hr2 (Nat.cast_nonneg (α:=ℝ) R),
    mul_le_mul_of_nonneg_left h2 h0,mul_le_mul_of_nonneg_left h3 h0,h0]
#print axioms mean_uniform

end OMA.A277312
