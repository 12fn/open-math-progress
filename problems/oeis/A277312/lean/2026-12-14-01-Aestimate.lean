import Acover
namespace OMA.A277312
open Finset Real Filter Asymptotics ArithmeticFunction

lemma W_eventual (k : ℕ) {C : ℝ} (_hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, C * W X ^ k ≤ Real.log X := by
  let u (X : ℕ) := 8 + Real.log (1 + Real.log X)
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop atTop := by
    unfold u
    exact tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ _ ht))
  have h := (isLittleO_pow_exp_atTop (n := k)).const_mul_left (2 * Real.exp 8 * C * Real.exp 14 ^ k)
  filter_upwards [hu.eventually (h.bound (by norm_num : (0:ℝ) < 1)),
    ht.eventually (eventually_ge_atTop 1)] with X hX hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul] at hX
  have he : Real.exp (u X) = Real.exp 8 * (1 + Real.log X) := by
    unfold u; rw [Real.exp_add,Real.exp_log (by linarith : 0 < 1 + Real.log X)]
  have hh := (le_abs_self _).trans hX
  rw [he] at hh
  change C * (Real.exp 14 * u X)^k ≤ Real.log X
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * Real.exp 8)
  nlinarith only [hh, mul_le_mul_of_nonneg_left hx (Real.exp_pos 8).le]

lemma prime_lower :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) / (8 * Real.log X) ≤
      ((Nat.primesLE ⌊(X:ℝ)/2⌋₊).card:ℝ) := by
  have ht := (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/16))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 16)] with X h hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)] at h
  have hx : 1 < (X:ℝ)/2 := by linarith
  have hlog := Real.log_pos hx
  have hl := Real.log_le_log (by positivity : 0 < (X:ℝ)/2) (by linarith : (X:ℝ)/2 ≤ X)
  have hu := Real.log_le_log (by positivity : 0 < (X:ℝ)/2+2) (by linarith : (X:ℝ)/2+2 ≤ X)
  rw [Nat.primesLE_card_eq_primeCounting]
  refine le_trans ?_ (Chebyshev.pi_ge' hx)
  have hlow : (X:ℝ)/8 ≤ ((X:ℝ)/2-1)*Real.log 2 - Real.log (X/2+2) := by
    nlinarith [le_abs_self (Real.log X),Real.log_two_gt_d9]
  rw [← div_div]
  exact div_le_div₀ (by linarith) hlow hlog hl

def exponentR (R : ℕ) := 1000*(R+1)
def levelR (R : ℕ) : ℕ := 2^(2^(4*(R+1)):ℕ)
def sizeR (R : ℕ) := levelR R ^ exponentR R

lemma level_ge (R : ℕ) : 2 ≤ levelR R := Nat.le_self_pow (by positivity) _

lemma level_tendsto : Tendsto levelR atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro R
  have h := Nat.lt_two_pow_self (n := 4*(R+1))
  have h' := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
  change R ≤ 2^(2^(4*(R+1)):ℕ)
  omega

lemma size_tendsto : Tendsto sizeR atTop atTop :=
  tendsto_atTop_mono (fun R => Nat.le_self_pow (show exponentR R ≠ 0 by
    unfold exponentR; omega) (levelR R)) level_tendsto

lemma divs_uniform {R m : ℕ} (hR : 4 ≤ R) (h : m ≤ sizeR R) :
    (divs (sizeR R) m).card ≤ levelR R ^ 350 := by
  let j := 3*(R+1)
  let V := levelR R
  have hj : 1 ≤ j := by unfold j; omega
  have hv := level_ge R
  have hj' : j ≤ 2^(R+1) := by
    unfold j
    clear h hv hj
    induction R, hR using Nat.le_induction with
    | base => decide
    | succ n h ih => rw [pow_succ _ (n+1)]; omega
  have hpow : (j^j)^(2^j) ≤ V^j := by
    rw [← pow_mul, mul_comm j, pow_mul]
    apply Nat.pow_le_pow_left
    calc
      j^(2^j) ≤ (2^j)^(2^j) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(j*2^j) := (pow_mul ..).symm
      _ ≤ 2^(2^(R+1)*2^j) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hj')
      _ = V := by rw [← pow_add, show R+1+j = 4*(R+1) by unfold j; omega]; rfl
  have hL : carmichael m ≤ sizeR R := by
    by_cases hm : m = 0
    · simp [hm]
    exact (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm))
      (carmichael_dvd_totient m)).trans ((Nat.totient_le m).trans h)
  refine le_trans (card_filter_le _ _) ?_
  apply le_of_pow_le_pow_left₀ (show j ≠ 0 by omega) (Nat.zero_le _)
  refine (FactorCounting.card_divisors_pow_le' hj _).trans ((Nat.mul_le_mul hpow hL).trans ?_)
  change V^j * V^exponentR R ≤ (V^350)^j
  rw [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hv) (by unfold j exponentR; omega)

lemma log_sizes (R : ℕ) :
    Real.log (levelR R) = (2:ℝ)^(4*(R+1)) * Real.log 2 ∧
    Real.log (sizeR R) = exponentR R * Real.log (levelR R) := by
  simp only [sizeR,levelR, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, and_self]

lemma log_size_low (R : ℕ) :
    (2:ℝ)^(4*(R+1)) ≤ Real.log (sizeR R) := by
  rw [(log_sizes R).2,(log_sizes R).1, mul_left_comm]
  apply le_mul_of_one_le_right (by positivity)
  have h : (2:ℝ) ≤ exponentR R := by exact_mod_cast (show 2 ≤ exponentR R by unfold exponentR; omega)
  nlinarith [Real.log_two_gt_d9]

lemma exponent_le_W (R : ℕ) : (exponentR R:ℝ) ≤ W (sizeR R) := by
  have h := log_size_low R
  have ht := Real.log_le_log (by positivity : (0:ℝ) < 2^(4*(R+1)))
    (show (2:ℝ)^(4*(R+1)) ≤ 1+Real.log (sizeR R) by linarith)
  rw [Real.log_pow] at ht
  unfold exponentR W
  push_cast at *
  have he : 1000 ≤ Real.exp 14 := by
    have h2 := Real.log_two_lt_d9
    have hh : Real.log ((2:ℝ)^10) ≤ 14 := by rw [Real.log_pow]; norm_num; linarith
    exact le_trans (by norm_num : (1000:ℝ) ≤ 2^10) ((Real.log_le_iff_le_exp (by norm_num)).mp hh)
  have h' : (R:ℝ) + 1 ≤ 8 + Real.log (1+Real.log (sizeR R)) := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) R]
  exact mul_le_mul he h' (by positivity) (by positivity)

lemma log_size_upper :
    ∀ᶠ R : ℕ in atTop, Real.log (sizeR R) ≤ (2:ℝ)^(5*R) := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (by norm_num : (1:ℝ) < 2))
    |>.bound (by norm_num : (0:ℝ) < 1/32000)
  filter_upwards [h,eventually_ge_atTop 1] with R h hr
  rw [pow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at h
  rw [(log_sizes R).2,(log_sizes R).1,show 5*R = R+4*R by omega,pow_add,
    show 4*(R+1) = 4*R+4 by omega,pow_add]
  have ha : (exponentR R:ℝ) * 2^4 ≤ (2:ℝ)^R := by
    unfold exponentR; push_cast
    linarith [show (1:ℝ) ≤ R by exact_mod_cast hr]
  have ha' : (exponentR R:ℝ) * 2^4 * Real.log 2 ≤ (2:ℝ)^R :=
    le_trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])) ha
  have ht := mul_le_mul_of_nonneg_right ha' (show 0 ≤ (2:ℝ)^(4*R) by positivity)
  linarith only [ht]

lemma log_size_level (R : ℕ) : 64 * (2:ℝ)^(5*R) ≤ levelR R := by
  have h : 6 + 5*R ≤ 2^(4*(R+1)) := by
    induction R with
    | zero => decide
    | succ n ih =>
      rw [show 4*(n+1+1) = 4*(n+1)+4 by omega,pow_add]
      omega
  rw [show (64:ℝ) = 2^6 by norm_num, ← pow_add]
  unfold levelR
  exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) h

lemma mass_fourth {R V X : ℕ} (hX : 2 ≤ X) (h : (2:ℝ)^(4*R) ≤ Real.log X) :
    coMass X V R ^ 4 ≤ (2*Real.exp 4)^2 * (Real.log X)^3 := by
  have hlog : 1 ≤ Real.log X := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans h
  have ht := coMass_bound (V := V) (R := R) hX
  have hr : coMass X V R ^ 2 ≤ ((2:ℝ)^R)^2 * (2*Real.exp 4 * Real.log X) := by
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [Real.exp_pos 4]
  calc
    _ = (coMass X V R ^ 2)^2 := by ring
    _ ≤ (((2:ℝ)^R)^2 * (2*Real.exp 4 * Real.log X))^2 :=
      pow_le_pow_left₀ (by positivity) hr _
    _ = (2*Real.exp 4)^2 * (Real.log X)^2 * 2^(4*R) := by rw [mul_comm 4 R,pow_mul]; ring
    _ ≤ (2*Real.exp 4)^2 * (Real.log X)^2 * Real.log X :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma weighted_eventually :
    ∀ᶠ R : ℕ in atTop,
    128 * (exponentR R:ℝ)^2 * W (sizeR R)^3 * coMass (sizeR R) (levelR R) R ≤
      Real.log (sizeR R) := by
  filter_upwards [size_tendsto.eventually (W_eventual 20
    (show 0 < (128:ℝ)^4*(2*Real.exp 4)^2 by positivity)),
    size_tendsto.eventually (eventually_ge_atTop 2)] with R h hx
  let X := sizeR R
  let V := levelR R
  have hlog := Real.log_pos (by exact_mod_cast hx : (1:ℝ) < X)
  have hwp := W_pos (show 1 ≤ X by omega)
  have hm := coMass_nonneg X V R
  have h' : (2:ℝ)^(4*R) ≤ Real.log X :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 4*R ≤ 4*(R+1) by omega)).trans
      (log_size_low R)
  have hb := mass_fourth (V := V) hx h'
  calc
    _ ≤ 128 * W X ^ 2 * W X ^ 3 * coMass X V R := by
      apply mul_le_mul_of_nonneg_right _ hm
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hwp.le _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (exponent_le_W R) _) (by norm_num)
    _ ≤ Real.log X := by
      apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) hlog.le
      calc
        _ = (128:ℝ)^4 * W X ^ 20 * coMass X V R ^ 4 := by ring
        _ ≤ (128:ℝ)^4 * W X ^ 20 * ((2*Real.exp 4)^2 * (Real.log X)^3) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ((128:ℝ)^4 * (2*Real.exp 4)^2 * W X ^ 20) * (Real.log X)^3 := by ring
        _ ≤ Real.log X * (Real.log X)^3 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

lemma bound_uniform :
    ∀ᶠ R : ℕ in atTop,
      ((cover (sizeR R) (levelR R) R).card : ℝ) + (sizeR R:ℝ) / levelR R <
        ((Nat.primesLE ⌊(sizeR R:ℝ)/2⌋₊).card:ℝ) := by
  filter_upwards [eventually_ge_atTop 4, size_tendsto.eventually prime_lower,
    log_size_upper, weighted_eventually] with R hR hp hu hw
  let A := exponentR R
  let V := levelR R
  let X := sizeR R
  have hv := level_ge R
  have hx : 2 ≤ X := hv.trans (Nat.le_self_pow (by unfold exponentR; omega) (levelR R))
  have hXpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hv1 : (1:ℝ) < V := by exact_mod_cast hv
  have hv0 : (0:ℝ) < V := by linarith
  have hvl := Real.log_pos hv1
  have hxl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have he : Real.log X = A*Real.log V := (log_sizes R).2
  have h1 : 64 * Real.log X ≤ V :=
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 64)).trans (log_size_level R)
  have h2 : (X:ℝ)/V ≤ X / (64 * Real.log X) :=
    div_le_div_of_nonneg_left hXpos.le (by positivity) h1
  have h3 : (X:ℝ)/(V:ℝ)^10 ≤ X / (64 * Real.log X) := by
    exact le_trans (div_le_div_of_nonneg_left hXpos.le hv0
      (le_self_pow₀ hv1.le (by decide))) h2
  have h4 : 4 * X * W X ^ 3 * coMass X V R / (Real.log V)^2 ≤ X / (32 * Real.log X) := by
    change 128*(A:ℝ)^2 * W X ^ 3 * coMass X V R ≤ Real.log X at hw
    rw [he] at hw ⊢
    have ha0 : (0:ℝ) < A := by unfold A exponentR; positivity
    have hw' : 128*(A:ℝ)*W X ^ 3 * coMass X V R ≤ Real.log V := by
      apply le_of_mul_le_mul_left _ ha0
      nlinarith only [hw]
    field_simp
    nlinarith only [hw']
  refine lt_of_lt_of_le ?_ hp
  refine lt_of_le_of_lt (add_le_add (cover_count (R := R) hx hv (fun _ h => divs_uniform hR h)) h2) ?_
  refine lt_of_le_of_lt (add_le_add_left (add_le_add h4 h3) _) ?_
  change (X:ℝ) / (32 * Real.log X) + X / (64 * Real.log X) + X / (64 * Real.log X)
    < X / (8 * Real.log X)
  field_simp
  norm_num

theorem avoids_growing_factors :
    ∀ᶠ R : ℕ in atTop, ∃ p > levelR R, p.Prime ∧ Real.log p ≤ (2:ℝ)^(5*R) ∧
      ∀ k < p^2, k - carmichael k = p → R < k.primeFactors.card := by
  filter_upwards [bound_uniform,log_size_upper] with R hc hu
  let A := exponentR R
  let V := levelR R
  have hv := level_ge R
  let X := V^A
  let P := Nat.primesLE ⌊(X:ℝ)/2⌋₊
  have hv0 : 0 < V := by omega
  have hsmall : V ≤ X/V := by
    rw [Nat.le_div_iff_mul_le hv0, ← sq]
    exact Nat.pow_le_pow_right hv0 (show 2 ≤ A by unfold A exponentR; omega)
  obtain ⟨p,hp,hout⟩ : ∃ p ∈ P, p ∉ cover X V R ∪ Icc 1 (X/V) := by
    by_contra! hn
    have hic : (Icc 1 (X/V)).card = X/V := by rw [Nat.card_Icc]; omega
    have hcard := (card_le_card (show P ⊆ cover X V R ∪ Icc 1 (X/V) from hn)).trans
      (card_union_le _ _)
    rw [hic] at hcard
    have hu : ((X/V:ℕ):ℝ) ≤ (X:ℝ)/V := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X V
    exact hc.not_ge ((Nat.cast_le (α := ℝ) |>.mpr hcard).trans
      (by rw [Nat.cast_add]; exact add_le_add le_rfl hu))
  obtain ⟨hpl,hpr⟩ := Nat.mem_primesLE.mp hp
  rw [mem_union, not_or, mem_Icc] at hout
  have hp1 := hpr.one_lt
  have hgt : X/V < p := by omega
  have h2p : 2*p ≤ X := by
    have hf := (Nat.cast_le (α := ℝ) |>.mpr hpl).trans
      (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/2))
    exact_mod_cast (show 2*(p:ℝ) ≤ X by linarith)
  have hpu : Real.log p ≤ Real.log X := Real.log_le_log (by positivity)
    (by exact_mod_cast (show p ≤ X by omega))
  refine ⟨p,by omega,hpr,hpu.trans hu,?_⟩
  intro k hk he
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hs hn
  have hpow : (V^1000)^R ≤ X/V := by
    rw [Nat.le_div_iff_mul_le hv0, ← pow_mul, ← pow_succ]
    exact Nat.pow_le_pow_right hv0 (show 1000*R+1 ≤ A by unfold A exponentR; omega)
  by_contra! hr
  exact hout.1 (cover_mem hv hpr (by omega) hpk (by omega) hs hr he (by omega) hn)

theorem avoids_bounded_factors (R B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ k < p^2, k - carmichael k = p → R < k.primeFactors.card := by
  obtain ⟨r,hr,hb,p,hp,hpr,_,ht⟩ := ((eventually_ge_atTop R).and
    ((level_tendsto.eventually (eventually_ge_atTop B)).and avoids_growing_factors)).exists
  exact ⟨p,hb.trans_lt hp,hpr,fun k hk he => hr.trans_lt (ht k hk he)⟩
#print axioms avoids_growing_factors
