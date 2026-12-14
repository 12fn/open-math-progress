import Counts
open OMA.S_oeis_a239430
namespace A239430.Local
noncomputable section
open Finset Filter Real

lemma upward {l r v : ℕ} (hlr : l ≤ r) (h₁ : intervalCount l < v)
    (h₂ : v ≤ intervalCount r) :
    ∃ i ∈ Ico l r, intervalCount (i+1) = v ∧ intervalCount i + 1 = v := by
  induction r,hlr using Nat.le_induction with
  | base => omega
  | succ r _ ih =>
    rcases lt_or_ge (intervalCount r) v with h|h
    · have := step_bounds r
      exact ⟨r,mem_Ico.mpr ⟨by omega,by omega⟩,by omega, by omega⟩
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,mem_Ico.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans r.lt_succ_self⟩,he⟩

def pk (z : ℕ) := (Ico 0 z).filter fun i => leftAt P i = 1
def sm (n y : ℕ) := (Ico n y).filter fun j => leftAt S j = 1

lemma pk_many (z : ℕ) : (intervalCount z).primeCounting ≤ (pk z).card + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  let A := (intervalCount z).primesLE
  have aux : (A.erase 3).card ≤ (pk z).card := by
    apply card_le_card_of_surjOn (fun i => intervalCount (i+1))
    intro p hp
    obtain ⟨hne,h⟩ := mem_erase.mp hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h
    have h0 : intervalCount 0 = 0 := by decide
    obtain ⟨i,hi,h1,h2⟩ := upward (Nat.zero_le z) (by rw [h0]; exact hp.pos : intervalCount 0 < p) hle
    have hn : ¬(intervalCount i).Prime := by
      intro hc
      have hc' := hc.eq_two_or_odd
      have := hc.two_le
      have hp' := hp.eq_two_or_odd
      omega
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,h1⟩
    simp [leftAt,P,h1,hp,hn]
  have : A.card ≤ (A.erase 3).card + 1 := by
    by_cases h : 3 ∈ A
    · rw [card_erase_of_mem h]; omega
    · simp [erase_eq_of_notMem h]
  exact this.trans (Nat.add_le_add_right aux _)


lemma sm_many {n y : ℕ} (h : n ≤ y) (hn : 0 < intervalCount n) :
    (intervalCount y).sqrt - (intervalCount n).sqrt ≤ (sm n y).card := by
  rw [← Nat.card_Ioc]
  apply card_le_card_of_surjOn (fun i => (intervalCount (i+1)).sqrt)
  intro u hu
  obtain ⟨hu₁,hu₂⟩ := mem_Ioc.mp hu
  obtain ⟨i,hi,h1,h2⟩ := upward h (Nat.sqrt_lt.mp hu₁) (Nat.le_sqrt.mp hu₂)
  have hu3 := Nat.sqrt_lt.mp hu₁
  have hn' : ¬ IsSquare (intervalCount i) := by
    rintro ⟨v,he⟩
    rcases le_or_gt u v with hh|hh
    · have := Nat.mul_le_mul hh hh
      omega
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt hh) (Nat.succ_le_of_lt hh)
      nlinarith
  have hs : IsSquare (intervalCount (i+1)) := ⟨u,h1⟩
  refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,?_⟩
  · simp [leftAt,S,hs,hn']
  · simp only [h1,Nat.sqrt_eq]


lemma pk_lower : ∀ᶠ n : ℕ in atTop,
    0.002 * n ≤ ((pk (n/100)).card : ℝ) * (Real.log n)^2 := by
  have ht : Tendsto (fun n : ℕ => n/100) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (100*b)] with n hn
    omega
  filter_upwards [log_small (r := 1/2) (ε := 0.01) (by norm_num) (by norm_num),ht.eventually F_bounds, (F_grows.comp ht).eventually theta_all,
    (F_grows.comp ht).eventually (eventually_ge_atTop 2), eventually_ge_atTop 200]
    with n hsmall hf hh hm hn
  let z := n/100
  have hz : 0 < z := by unfold z; omega
  have hzn : z ≤ n := Nat.div_le_self _ _
  change 2 ≤ intervalCount z at hm
  have hi := F_upper z
  have hs : 0.920 * intervalCount z ≤
      (Nat.primeCounting (intervalCount z):ℝ) * Real.log (intervalCount z) :=
    hh.1.trans (Chebyshev.theta_le_pi_mul_log _)
  have hz' : (n:ℝ) ≤ 200*z := by
    exact_mod_cast (show n ≤ 200*z by unfold z; omega)
  have hl : 0 ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  have h1 : 0.71 * z ≤ (intervalCount z : ℝ) * Real.log n := by
    apply hf.1.trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast hzn)) (by positivity)
  have h2 : 0.920 * intervalCount z ≤ (((pk z).card + 1 : ℕ) : ℝ) * Real.log n := by
    apply hs.trans
    exact mul_le_mul (by exact_mod_cast pk_many z)
      (Real.log_le_log (by positivity) (by exact_mod_cast hi.trans hzn))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ intervalCount z by omega))) (by positivity)
  have hh' := mul_le_mul_of_nonneg_right h2 hl
  change _ ≤ ((pk z).card : ℝ) * (Real.log n)^2
  rw [← Real.sqrt_eq_rpow] at hsmall
  push_cast at hh'
  have hls := pow_le_pow_left₀ hl hsmall 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))] at hls
  nlinarith


lemma sm_lower : ∀ᶠ n : ℕ in atTop, 0.01 * √(n:ℝ) ≤
    ((sm n (2*n-n/100)).card : ℝ) * Real.log n := by
  filter_upwards [F_grows.eventually (eventually_ge_atTop 1), F_separation,log_small (r := 1/2) (ε := 0.005)
    (by norm_num) (by norm_num),eventually_ge_atTop 2] with n hf h hlog hn
  let y := 2*n-n/100
  have hn' : n ≤ y := by unfold y; omega
  have hy : y ≤ 2*n := Nat.sub_le _ _
  have h1 := h y (by unfold y; omega) hy
  have hl : (0:ℝ) ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  rw [← Real.sqrt_eq_rpow] at hlog
  have hh : (intervalCount y:ℝ) - intervalCount n ≤
      4 * √(n:ℝ) * ((sm n y).card + 1 : ℝ) := by
    apply (root_gap n y hy (by omega)).trans
    gcongr
    exact sm_many hn' hf
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hh hl)
  have h3 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg n)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < √(n:ℝ))).mp
  change _ ≤ _ * ((↑(sm n y).card : ℝ) * Real.log n)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]




def startRich (n T : ℕ) := (Ioc n (2*n)).filter fun s => T ≤ starts (s-2)

lemma start_fiber (s z n y : ℕ) :
    ((pk z ×ˢ sm n y).filter (fun p => p.1+p.2+2 = s)).card ≤ starts (s-2) := by
  let Z := (range (s-2+1)).filter fun i =>
    leftAt P i = 1 ∧ leftAt S (s-2-i) = 1
  have h : Z.card ≤ starts (s-2) := by
    rw [starts,conv,card_filter]
    apply sum_le_sum
    intro i _
    split
    · rename_i hx
      rw [hx.1,hx.2]
    · omega
  apply le_trans _ h
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_product.mp h1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hl).2,
      by rw [show s-2-p.1=p.2 by omega]; exact (mem_filter.mp hr).2⟩
  · intro p hp q hq he
    have h1 := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp hq).2
    exact Prod.ext he (by omega)


lemma starts_rect {n y z : ℕ} (hb : z+y ≤ 2*n) (T : ℕ) :
    (pk z).card * (sm n y).card ≤ (startRich n T).card * (sm n y).card + 2*n*T := by
  let pairs := pk z ×ˢ sm n y
  let fiber := fun s => pairs.filter fun p => p.1+p.2+2 = s
  have total : ∑ s ∈ Ioc n (2*n), (fiber s).card = pairs.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter pairs _ (fun p => p.1 + p.2 + 2)]
    congr 1
    apply filter_true_of_mem
    intro p hp
    obtain ⟨hk, hm⟩ := mem_product.mp hp
    obtain ⟨_,h1⟩ := mem_Ico.mp (mem_filter.mp hk).1
    obtain ⟨h2,h3⟩ := mem_Ico.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have bound (s : ℕ) : (fiber s).card ≤
      (if T ≤ starts (s-2) then (sm n y).card else 0) + T := by
    split
    · apply Nat.le_add_right_of_le
      apply card_le_card_of_injOn Prod.snd
      · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext (by omega) he
    · exact (start_fiber s z n y).trans (by omega)
  rw [← card_product, ← total]
  apply (sum_le_sum (fun s _ => bound s)).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right T (Nat.sub_le _ _)) _

theorem dyadic_start_many : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    200000 * T * (Real.log n)^3 ≤ √(n:ℝ) →
    0.001 * n ≤ ((startRich n T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [pk_lower,sm_lower,eventually_ge_atTop 2] with n hk hm hn
  intro T ht
  let y := 2*n-n/100
  let z := n/100
  have h0 : 0 < (n:ℝ) := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp : 0 < ((sm n y).card : ℝ) := by
    have hmp : 0 < ((sm n y).card : ℝ) * Real.log n :=
      lt_of_lt_of_le (by positivity) hm
    exact pos_of_mul_pos_left hmp hl.le
  refine rect_est h0 hp hl hk hm ht ?_
  have hh := starts_rect (n := n) (y := y) (z := z)
    (by unfold y z; omega) T
  exact_mod_cast hh


theorem dyadic_start_power : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    T^8 ≤ n → 0.001 * n ≤ ((startRich n T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [dyadic_start_many,log_small (r := 1/8) (ε := 0.01)
    (by norm_num) (by norm_num),eventually_ge_atTop 1] with n h hs hn
  intro T ht
  let r := (n:ℝ)^(1/8:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have ht' : (T:ℝ) ≤ r := by
    have ha : (T:ℝ)^8 ≤ n := by exact_mod_cast ht
    have hb : r^8 = (n:ℝ) := by
      unfold r
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hr (ha.trans hb.ge)
  have hr4 : r^4 = √(n:ℝ) := by
    unfold r
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply h T
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ 200000 * r * (0.01*r)^3 := by gcongr
    _ = 0.2 * r^4 := by ring
    _ ≤ _ := by rw [hr4]; nlinarith [Real.sqrt_nonneg n]

theorem dyadic_start_hit : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T^8 ≤ n →
    ∃ s ∈ Ioc n (2*n), T ≤ starts (s-2) := by
  filter_upwards [dyadic_start_power,eventually_ge_atTop 1] with n h hn
  intro T ht
  have hp := h T ht
  have hc : 0 < (startRich n T).card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at hp
    exact (by positivity : (0:ℝ) < 0.001 * n).not_ge hp
  obtain ⟨s,h1⟩ := card_pos.mp hc
  exact ⟨s,mem_filter.mp h1⟩




lemma run_balance {b c : ℕ} (h : b ≤ c) :
    runs c + ∑ i ∈ Ico b c, ends i = runs b + ∑ i ∈ Ico b c, starts i := by
  have he := runs_sum c
  rw [← sum_range_add_sum_Ico ends h,← sum_range_add_sum_Ico starts h] at he
  have := runs_sum b
  omega

theorem valley :
    ∀ᶠ n : ℕ in atTop, a (n+1) < 2 → ∀ T : ℕ, T^8 ≤ n/2 →
      ∃ l ∈ Ico (n/2) n, ∃ u ∈ Ioc n (2*n+1),
        T + ∑ i ∈ Ico l n, starts i ≤ 1 + ∑ i ∈ Ico l n, ends i ∧
        T + ∑ i ∈ Ico n u, ends i ≤ 1 + ∑ i ∈ Ico n u, starts i := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp dyadic_start_hit
  filter_upwards [eventually_ge_atTop (2*B+4)] with n hn
  intro ha T ht
  obtain ⟨s,hs,hs'⟩ := hB (n/2) (by omega) T ht
  obtain ⟨t,ht',htt⟩ := hB (n+1) (by omega) T (by omega)
  rw [mem_Ioc] at hs ht'
  have hs1 := hs'.trans (starts_le _)
  have ht1 := htt.trans (starts_le _)
  rw [show s-2+1=s-1 by omega] at hs1
  rw [show t-2+1=t-1 by omega] at ht1
  refine ⟨s-1,mem_Ico.mpr ⟨by omega,by omega⟩, t-1,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [runs_count] at ha
  have h1 := run_balance (show s-1 ≤ n by omega)
  have h2 := run_balance (show n ≤ t-1 by omega)
  omega

