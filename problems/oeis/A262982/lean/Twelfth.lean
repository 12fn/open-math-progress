import Eleventh
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Tail
open Products Frequencies Averages Variance Residues Periods Blocks Spread Major Cover
open Filter Topology
variable {N : ℕ} [NeZero N]

noncomputable def gain (K : ℕ) := (K:ℝ)^((1:ℝ)/112)
noncomputable def series := ∑' j : ℕ, 1/(j:ℝ)^(1+(1:ℝ)/112)
lemma series_nn : 0 ≤ series := tsum_nonneg (fun _ => by positivity)
lemma gain_pos {K : ℕ} (hk : 0 < K) : 0 < gain K := by unfold gain;positivity

lemma gain_pow (K : ℕ) : gain K ^ 112 = K := by
  rw [gain,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma gain_mono : Monotone gain := by
  intro x y h
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

lemma gain_ge {K : ℕ} (h : 0 < K) : 1 ≤ gain K := by
  simpa [gain] using gain_mono (show 1 ≤ K from h)

lemma eta_le {q K : ℕ} (hq : 0 < q) (hK : 0 < K) :
    gain K * eta K q ≤ gain q := by
  rw [eta]
  split
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have hk : gain K ≤ K := by
      rw [gain]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show 1 ≤ (K:ℝ) by exact_mod_cast hK) (show (1:ℝ)/112 ≤ 1 by norm_num)
    exact hk.trans (le_mul_of_one_le_left (by positivity) (gain_ge hq))
  · rename_i h
    rw [mul_one]
    exact gain_mono (by omega)

lemma sum_eta {K : ℕ} (hK : 0 < K) (Q : ℕ) :
    gain K * (∑ q ∈ Icc 1 Q, eta K q / den q) ≤ series := by
  rw [mul_sum]
  apply le_trans _ ((Real.summable_one_div_nat_rpow.mpr
    (show 1 < (1+(1:ℝ)/112) by norm_num)).sum_le_tsum (Icc 1 Q) (fun _ _ => by positivity))
  refine sum_le_sum fun q hq => ?_
  have hp := (mem_Icc.mp hq).1
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hp)
  have hd : den q = gain q*((q:ℝ)^(1+(1:ℝ)/112)) := by
    rw [den,root,gain,← Real.rpow_add hq']
    rw [← Real.rpow_one (q:ℝ)]
    exact (by
      conv_lhs => rhs; rw [Real.rpow_one]
      conv_rhs => lhs; rw [Real.rpow_one]
      rw [← Real.rpow_add hq']
      congr 1
      norm_num)
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_right (eta_le hp hK) (den_pos q hp).le).trans
  rw [hd, div_mul_eq_div_div, div_self (gain_pos hp).ne']


def Q (m : ℕ) := 24*(m^20)^7
def R (m : ℕ) := 216*(m^20)^15
def costConst : ℕ := 11520000*24^4*216^3*4

lemma size_conditions {m t : ℕ} (hm : 1 ≤ m) (h : 432*m^1462 ≤ t) :
    64*(m^20)^4 ≤ t ∧ Q m ≤ t ∧ 2*R m ≤ t^4 := by
  simp only [Q,R,← pow_mul]
  have h₁ := Nat.pow_le_pow_right hm (show 20*4 ≤ 1462 by decide)
  have h₂ := Nat.pow_le_pow_right hm (show 20*7 ≤ 1462 by decide)
  have h₃ := Nat.pow_le_pow_right hm (show 20*15 ≤ 1462 by decide)
  have := Nat.le_self_pow (by decide : 4 ≠ 0) t
  omega

lemma remainder_small {m t : ℕ} (ht : 1 < t) (h : 432*m^1462 ≤ t)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (htg : costConst*G ≤ t) :
    G*(Q m:ℝ)*remainder (Q m) (R m) t ≤ 1 := by
  have h' : (m:ℝ)^1462 ≤ t := by exact_mod_cast (show m^1462 ≤ t by omega)
  have hlog := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  rw [remainder,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ G*(Q m:ℝ)*(11520000*(Q m:ℝ)^3*(R m:ℝ)^3*(2*(m:ℝ))^2) := by gcongr
    _ = costConst*G*(m:ℝ)^1462 := by
      unfold Q R costConst
      push_cast
      ring
    _ ≤ _ := by rw [sq];exact mul_le_mul htg h' (by positivity) (by positivity)

lemma log_factor {m t : ℕ} (ht : 1 < t) (hm : 1 ≤ m) (hl : Real.log t ≤ 2*m) :
    17+16*Real.log (2*(t:ℝ)^2) ≤ 100*m := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith

lemma minor_small {t m : ℕ} (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G δ : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (he : ((m^20:ℕ):ℝ)*δ^8 ≤ 1024*(t:ℝ)^8) :
    G*(Real.log t)^2*4*δ^2*(17+16*Real.log (2*t^2)) ≤ (t:ℝ)^2 := by
  push_cast at he
  have hδ : (m:ℝ)^5*δ^2 ≤ 6*(t:ℝ)^2 := by
    by_contra! h'
    have hh := pow_lt_pow_left₀ h' (by positivity) (by decide : (4:ℕ) ≠ 0)
    nlinarith only [hh,he,show (0:ℝ) ≤ (t:ℝ)^8 by positivity]
  have ht' := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ G*(2*(m:ℝ))^2*4*δ^2*(100*m) := by
      apply (mul_le_mul_of_nonneg_left (log_factor ht hm hl) (by positivity)).trans
      gcongr
    _ = (9600*G)*((m:ℝ)^3*δ^2)/6 := by ring
    _ ≤ (m:ℝ)*((m:ℝ)^4*δ^2)/6 := by gcongr;norm_num
    _ = (m:ℝ)^5*δ^2/6 := by ring
    _ ≤ _ := by linarith


noncomputable def bound := 1387200*C*series+2

lemma bound_pos : 0 < bound := by
  have := C_nonneg
  have := series_nn
  unfold bound;positivity

lemma minor_total {t m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (hs : 64*(m^20)^4 ≤ t) (w L : ℕ) :
    G * (Real.log t)^2 * ∑ k ∈ (arcs N t (m^20))ᶜ, ‖coeff t w L k‖^2 ≤ baseMass N t L := by
  obtain ⟨δ,_,he,hc⟩ := outside hN hs (by positivity) w L
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans
  unfold baseMass
  convert! mul_le_mul_of_nonneg_right (minor_small ht hm hl hg hmg he)
    (show 0 ≤ (N:ℝ)*t^4*L^2 by positivity) using 1 <;> ring

theorem total {t w L K m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hd : ∀ q ∈ Icc 1 (Q m), q ∣ N)
    (hm : 1 ≤ m) (hs : 432*m^1462 ≤ t) (hl : Real.log t ≤ 2*m)
    (hmg : 9600*gain K ≤ m) (htg : costConst*gain K ≤ t) :
    gain K*(Real.log t)^2*(∑ k : ZMod N, ‖coeff t w L k‖^2) ≤ baseMass N t L*bound := by
  obtain ⟨hs₁,hs₂,hs₃⟩ := size_conditions hm hs
  have hg := (gain_pos hK).le
  have h₁ := major_sum_bound hN ht hw hK hwK hL hs₂ (by positivity) hs₃ hd
  have h₂ := minor_total hN ht hm hl hg hmg hs₁ w L
  have h₃ := remainder_small ht hs hl hg htg
  have h₄ := sum_eta hK (Q m)
  have hc := C_nonneg
  have h₅ := add_le_add (mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1387200*C by positivity)) h₃
  rw [← sum_add_sum_compl (arcs N t (m^20)),mul_add]
  have hh := mul_le_mul_of_nonneg_left h₁ hg
  rw [← mul_assoc] at hh
  apply (add_le_add hh h₂).trans
  unfold bound
  unfold Q R at h₅
  convert! add_le_add_left (mul_le_mul_of_nonneg_left h₅ (baseMass_nn N t L)) (baseMass N t L)
    using 1 <;> ring

lemma large_log (G : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ 432*m^1462 ≤ t ∧ Real.log t ≤ 2*m ∧
      9600*G ≤ m ∧ costConst*G ≤ t := by
  have he := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1462 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hh := he.eventually (gt_mem_nhds (show (0:ℝ) < 1/432 by norm_num))
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hh,hl.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop (9600*G+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (costConst*G)),
    eventually_gt_atTop 1] with t ht h₂ h₃ h₄ ht'
  simp only [Function.comp_apply, one_mul,add_zero] at ht h₂ h₃
  have h := Nat.lt_floor_add_one (Real.log t)
  have h' := Nat.floor_le (show 0 ≤ Real.log t by linarith)
  refine ⟨⌊Real.log t⌋₊,?_,?_,by linarith,by linarith,h₄⟩
  · exact_mod_cast (show 1 ≤ (⌊Real.log t⌋₊:ℝ) by linarith)
  · have ha := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp ht
    have hb := pow_le_pow_left₀ (by positivity) h' 1462
    exact_mod_cast (show 432*(⌊Real.log t⌋₊:ℝ)^1462 ≤ t by linarith only [ha,hb])


noncomputable def loss (w : ℕ) : ℝ :=
  65536*(((2*w:ℕ):ℝ)/((2*w).totient:ℝ))^47

lemma loss_pos {w : ℕ} (hw : 0 < w) : 0 < loss w := by
  have := Nat.totient_pos.mpr (show 0 < 2*w by omega)
  unfold loss
  positivity

lemma loss_log {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, loss w*Real.log t ≤ t := by
  have he := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hp := loss_pos hw
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < 1/loss w by positivity)),
    eventually_gt_atTop 0] with t ht ht'
  simp only [Function.comp_apply,one_mul,add_zero,pow_one] at ht
  linarith [(div_lt_div_iff₀ (by positivity) hp).mp ht]

lemma surplus {w t : ℕ} (hw : 0 < w) (ht : 1 < t)
    (hl : loss w*Real.log t ≤ t) (L : ℕ) :
    32768*((2*w:ℕ):ℝ)^47*((L:ℝ)+(L:ℝ)*t/(loss w*Real.log t))*Real.log t ≤
      (L:ℝ)*t*((2*w).totient:ℝ)^47 := by
  have hg := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  have hd := loss_pos hw
  have hm := Nat.totient_pos.mpr (show 0 < 2*w by omega)
  have hb : (L:ℝ) ≤ L*t/(loss w*Real.log t) :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hl (by positivity))
  calc
    _ ≤ 32768*((2*w:ℕ):ℝ)^47*(2*((L:ℝ)*t/(loss w*Real.log t)))*Real.log t := by
      gcongr;linarith
    _ = _ := by unfold loss;field_simp;ring

lemma cancel {t L w K s : ℕ} (ht : 1 < t) (hw : 0 < w) (hL : 0 < L)
    (h : gain K*(Real.log t)^2*((N:ℝ)*s*(L*t/(loss w*Real.log t))^2) ≤
      baseMass N t L*bound) :
    gain K*s ≤ (t:ℝ)^4*(loss w)^2*bound := by
  have hg := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  have hd := loss_pos hw
  have := NeZero.pos N
  apply le_of_mul_le_mul_left _
    (show 0 < (N:ℝ)*L^2*t^2/(loss w)^2 by positivity)
  unfold baseMass at h
  convert! h using 1 <;> field_simp

theorem scaled_count {K w : ℕ} (hK : 0 < K) (hw : 0 < w)
    (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ≤ 1) →
      gain K*#S ≤ (t:ℝ)^4*(loss w)^2*bound := by
  filter_upwards [large_log (gain K),loss_log hw,variance_local hw,
    eventually_gt_atTop (64*w*K),eventually_gt_atTop 1] with t hm hl hv ht ht'
  intro S hS
  obtain ⟨m,hm,hs,hlog,hmg,htg⟩ := hm
  let N := (18*t^4+1)*(Q m).factorial
  have hN : 18*t^4 < N := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have : NeZero N := ⟨(Nat.zero_lt_of_lt hN).ne'⟩
  have hd (q : ℕ) (hq : q ∈ Icc 1 (Q m)) : q ∣ N :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2) _
  let L := 64*t^3
  have hp : 0 < L := by unfold L;positivity
  have hL : L*w*K < t^4 := by
    unfold L
    convert! Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < t^3) using 1 <;> ring
  have hL' : L*w < t^4 := (Nat.le_mul_of_pos_right _ hK).trans_lt hL
  have hu := total hN ht' hL' hK hwK hL.le hd hm hs hlog hmg htg
  have := Real.log_pos (show 1 < (t:ℝ) by exact_mod_cast ht')
  have := loss_pos hw
  have hb := hv hN (le_refl L) hL' hS (by positivity) (surplus hw ht' hl L)
  exact cancel ht' hw hp ((mul_le_mul_of_nonneg_left hb
    (mul_nonneg (gain_pos hK).le (sq_nonneg _))).trans hu)

#print axioms scaled_count
