import Rec
open OMA.S_oeis_a239430
namespace A239430.Record
open Local Finset Filter Real
noncomputable section

def peak (n : ℕ) := (range (n+1)).sup intervalCount

lemma le_peak {t n : ℕ} (h : t ≤ n) : intervalCount t ≤ peak n :=
  le_sup (f:=intervalCount) (mem_range.mpr (by omega))

lemma peak_witness (n : ℕ) : ∃ i ≤ n, intervalCount i = peak n := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (s:=range (n+1))
    (by exact ⟨0,mem_range.mpr (by omega)⟩) intervalCount
  rw [mem_range] at hi
  exact ⟨i,by omega,he.symm⟩

lemma peak_le (n : ℕ) : peak n ≤ n := by
  obtain ⟨i,hi,he⟩ := peak_witness n
  rw [← he]
  exact (F_upper i).trans hi

lemma log_ratio {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hl : 1 ≤ log x) :
    x * log y ≤ y * log x := by
  have hy := hx.trans_le h
  have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hh
  have hg := mul_le_mul_of_nonneg_left hh hx.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at hg
  nlinarith

theorem peak_bound : ∀ᶠ n : ℕ in atTop,
    (peak n:ℝ) * log n ≤ 1.304*n := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (F_bounds.and (log_grows.eventually (eventually_ge_atTop 1)))
  filter_upwards [F_grows.eventually (eventually_ge_atTop (B+1))] with n hn
  obtain ⟨i,hi,he⟩ := peak_witness n
  have hl := le_peak (le_refl n)
  have hb : B+1 ≤ i := by have := F_upper i; omega
  have h1 := (hB i (by omega)).1.2
  have h2 : 1 ≤ log (i:ℝ) := (hB i (by omega)).2
  have hi0 : 0 < i := by omega
  have h3 := log_ratio (by positivity) (by exact_mod_cast hi : (i:ℝ) ≤ n) h2
  rw [← he]
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < i)).mp
  nlinarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) (intervalCount i))]

lemma peak_separation : ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 197*n ≤ 100*y → y ≤ 2*n →
    0.066 * n ≤ ((intervalCount y : ℝ) - peak n) * Real.log n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 F_bounds
  filter_upwards [peak_bound,eventually_ge_atTop (B+2),
    log_grows.eventually (eventually_ge_atTop 50)] with n h1 hn hl
  intro y hy hu
  have h2 := (hB y (by omega)).1
  have hp : 0 < y := by omega
  have hn0 : 0 < n := by omega
  change (50 : ℝ) ≤ Real.log n at hl
  have h3 := Real.log_le_log (by positivity : (0:ℝ) < y)
    (by exact_mod_cast hu : (y:ℝ) ≤ 2*n)
  rw [Real.log_mul (by norm_num) (by positivity)] at h3
  have h4 : (197:ℝ)*n ≤ 100*y := by exact_mod_cast hy
  have h5 := mul_le_mul_of_nonneg_left
    (show Real.log y ≤ 1.02*Real.log n by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) (intervalCount y))
  linarith [Nat.cast_nonneg (α := ℝ) n]


def primeRec (z : ℕ) := (primesTo z).filter fresh
def squareRec (n y : ℕ) := (squaresFrom n y).filter fresh

lemma rec_primes (z : ℕ) : Nat.primeCounting (intervalCount z) ≤ (primeRec z).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card_of_surjOn intervalCount
  intro v hv
  obtain ⟨hv,hp⟩ := Nat.mem_primesLE.mp hv
  obtain ⟨h1,h2⟩ := visit_spec v
  have h3 : 0 < visit v := hp.pos.trans_le (h1.ge.trans (F_upper _))
  exact ⟨visit v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h3,visit_le hv⟩,
    h1.symm ▸ hp⟩,h2⟩,h1⟩

lemma rec_squares (n y : ℕ) :
    (intervalCount y).sqrt - (peak n).sqrt ≤ (squareRec n y).card := by
  rw [← Nat.card_Ioc]
  apply card_le_card_of_surjOn (fun m => (intervalCount m).sqrt)
  intro u hu
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hu
  have hn : n < rs u := by
    by_contra! hn
    have := le_peak hn
    rw [rs_level] at this
    exact (Nat.sqrt_lt.mp hl).not_ge this
  refine ⟨rs u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,visit_le (Nat.le_sqrt.mp hh)⟩,
    ⟨u,rs_level u⟩⟩,(visit_spec _).2⟩,?_⟩
  dsimp
  rw [rs_level,Nat.sqrt_eq]

lemma rec_K : ∀ᶠ n : ℕ in atTop,
    0.002 * n ≤ ((primeRec (n/100)).card : ℝ) * (Real.log n)^2 := by
  have ht : Tendsto (fun n : ℕ => n/100) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (100*b)] with n hn
    omega
  filter_upwards [ht.eventually F_bounds, (F_grows.comp ht).eventually theta_all,
    (F_grows.comp ht).eventually (eventually_ge_atTop 2), eventually_ge_atTop 200]
    with n hf hh hm hn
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
  have h2 : 0.920 * intervalCount z ≤ ((primeRec z).card : ℝ) * Real.log n := by
    apply hs.trans
    exact mul_le_mul (by exact_mod_cast rec_primes z)
      (Real.log_le_log (by positivity) (by exact_mod_cast hi.trans hzn))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ intervalCount z by omega))) (by positivity)
  have hh' := mul_le_mul_of_nonneg_right h2 hl
  change _ ≤ ((primeRec z).card : ℝ) * (Real.log n)^2
  nlinarith


lemma peak_gap (n y : ℕ) (hy : y ≤ 2*n) (hn : 1 ≤ n) :
    (intervalCount y:ℝ) - peak n ≤
      4 * √(n:ℝ) * (↑((intervalCount y).sqrt - (peak n).sqrt : ℕ) + 1) := by
  let u := (intervalCount y).sqrt
  let v := (peak n).sqrt
  have hu : (u:ℝ)^2 ≤ 2 * n := by
    exact_mod_cast (show u^2 ≤ 2*n by
      rw [pow_two]; exact (Nat.sqrt_le _).trans ((F_upper y).trans hy))
  have hv : (v:ℝ)^2 ≤ (peak n:ℝ) := by
    exact_mod_cast (show v^2 ≤ peak n by rw [pow_two]; exact Nat.sqrt_le _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hnn := Real.sqrt_nonneg (n:ℝ)
  have h1 : (u:ℝ) ≤ 2*√(n:ℝ) := by nlinarith
  have h2 : (v:ℝ) ≤ √(n:ℝ) := by
    nlinarith [show (peak n:ℝ) ≤ n by exact_mod_cast peak_le n]
  have h3 : 1 ≤ √(n:ℝ) := by nlinarith
  have hh : (intervalCount y : ℝ) < ((u:ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (intervalCount y)
  have hd : (u:ℝ) + 1 - v ≤ ↑(u-v : ℕ) + (1:ℝ) := by
    have ht : (u:ℝ) ≤ ↑(u-v : ℕ) + (v:ℝ) := by
      exact_mod_cast (show u ≤ u-v+v by omega)
    linarith
  calc
    _ ≤ ((u:ℝ)+1+v)*((u:ℝ)+1-v) := by nlinarith
    _ ≤ ((u:ℝ)+1+v)*(↑(u-v : ℕ) + 1) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma rec_M : ∀ᶠ n : ℕ in atTop, 0.01 * √(n:ℝ) ≤
    ((squareRec n (2*n-n/100)).card : ℝ) * Real.log n := by
  filter_upwards [peak_separation,log_small (r := 1/2) (ε := 0.005)
    (by norm_num) (by norm_num),eventually_ge_atTop 2] with n h hlog hn
  let y := 2*n-n/100
  have hn' : n ≤ y := by unfold y; omega
  have hy : y ≤ 2*n := Nat.sub_le _ _
  have h1 := h y (by unfold y; omega) hy
  have hl : (0:ℝ) ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  rw [← Real.sqrt_eq_rpow] at hlog
  have hh : (intervalCount y:ℝ) - peak n ≤
      4 * √(n:ℝ) * ((squareRec n y).card + 1 : ℝ) := by
    apply (peak_gap n y hy (by omega)).trans
    gcongr
    exact rec_squares n y
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hh hl)
  have h3 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg n)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < √(n:ℝ))).mp
  change _ ≤ _ * ((↑(squareRec n y).card : ℝ) * Real.log n)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]



def recordRich (n B T : ℕ) := (Ioc n B).filter fun s => T ≤ (both s).card

lemma partition_records {N B y z : ℕ} (hb : z+y ≤ B) (T : ℕ) :
    (primeRec z).card * (squareRec N y).card ≤
      (recordRich N B T).card * (squareRec N y).card + B * T := by
  let pairs := primeRec z ×ˢ squareRec N y
  let fiber := fun n => pairs.filter fun p => p.1+p.2 = n
  have total : ∑ n ∈ Ioc N B, (fiber n).card = pairs.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter pairs _ (fun p => p.1 + p.2)]
    congr 1
    apply filter_true_of_mem
    intro p hp
    obtain ⟨hk, hm⟩ := mem_product.mp hp
    obtain ⟨_,h1⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hk).1).1
    obtain ⟨h2,h3⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have bound (n : ℕ) : (fiber n).card ≤
      (if T ≤ (both n).card then (squareRec N y).card else 0) + T := by
    split
    · apply Nat.le_add_right_of_le
      apply card_le_card_of_injOn Prod.snd
      · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext (by omega) he
    · rename_i h
      apply le_trans _ (show (both n).card ≤ 0 + T by omega)
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hh,hs⟩ := mem_filter.mp hp
        obtain ⟨h1,h2⟩ := mem_product.mp hh
        obtain ⟨hk,hp'⟩ := mem_filter.mp (mem_filter.mp h1).1
        obtain ⟨hm,hs'⟩ := mem_filter.mp (mem_filter.mp h2).1
        rw [mem_Ioc] at hk hm
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.1,by omega⟩,hp',?_⟩
        rw [show n-p.1 = p.2 by omega]
        exact ⟨hs',(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext he (by omega)
  rw [← card_product, ← total]
  apply (sum_le_sum (fun n _ => bound n)).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right T (Nat.sub_le _ _)) _


theorem records_many : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    200000 * T * (Real.log n)^3 ≤ √(n:ℝ) →
    0.001 * n ≤ ((recordRich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [rec_K,rec_M,eventually_ge_atTop 2] with n hk hm hn
  intro T ht
  let y := 2*n-n/100
  let z := n/100
  have h0 : 0 < (n:ℝ) := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp : 0 < ((squareRec n y).card : ℝ) := by
    have hmp : 0 < ((squareRec n y).card : ℝ) * Real.log n :=
      lt_of_lt_of_le (by positivity) hm
    exact pos_of_mul_pos_left hmp hl.le
  refine rect_est h0 hp hl hk hm ht ?_
  have hh := partition_records (N := n) (B := 2*n) (y := y) (z := z)
    (by unfold y z; omega) T
  exact_mod_cast hh


theorem records_power : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    T^8 ≤ n → 0.001 * n ≤ ((recordRich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [records_many,log_small (r := 1/8) (ε := 0.01)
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


theorem simultaneous_rich : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T^8 ≤ n →
    0.001*n ≤ (((Ioc n (2*n)).filter (fun s =>
      T ≤ a s ∧ T ≤ (gb (2*s-2)).card + 1)).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [records_power] with n h
  intro T ht
  apply (h T ht).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s hs
  obtain ⟨hs,ht⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs, ht.trans (both_le s), ht.trans (both_le_goldbach s)⟩


def blocked (k : ℕ) : Prop :=
  2 < k ∧ (2*k-1).Prime ∧ ((2*k+1).Prime ∨ (k+1).Prime)

instance (k : ℕ) : Decidable (blocked k) := by unfold blocked; infer_instance

lemma blocked_of_change {k : ℕ} (hk : 0 < k) (hr : fresh k)
    (h : intervalCount (k+1) ≠ intervalCount k) : blocked k := by
  have h2 : 2 < k := by
    by_contra! hx
    interval_cases k <;> exact (h (by decide)).elim
  refine ⟨h2, (first_step (by omega) hr).1,?_⟩
  exact (changes hk (Ne.symm h)).elim (fun h => .inr h.1) (fun h => .inl h.2)

lemma blocked_residue {k : ℕ} (h : blocked k) : k%6 = 0 ∨ k%6 = 3 ∨ k%6 = 4 := by
  have aux (n : ℕ) (hn : 3 < n) (hp : n.Prime) : n%3 ≠ 0 := by
    intro he
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  obtain ⟨hk,h1,h2⟩ := h
  have := aux _ (by omega) h1
  rcases h2 with h2|h2
  · have := aux _ (by omega) h2
    have hk6 : k%6 < 6 := Nat.mod_lt k (by decide)
    interval_cases hv : k%6 <;> omega
  · have := h2.eq_two_or_odd
    omega

def stopped (s : ℕ) := (both s).filter fun k => blocked k ∧ blocked (s-k)

lemma no_stopped {s : ℕ} (hs : s%6 = 5) : stopped s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hk
  have := mem_Ico.mp (mem_filter.mp hi).1
  have := blocked_residue h1
  have := blocked_residue h2
  omega

def send (k : ℕ) := if intervalCount (k+1) = intervalCount k then k+1 else k

lemma send_inj {i j : ℕ} (hi : fresh i) (hj : fresh j) (he : send i = send j) : i = j := by
  unfold send at he
  split_ifs at he
  · omega
  · have h : i < j := by omega
    have := hj i h
    rw [← he] at this
    omega
  · have h : j < i := by omega
    have := hi j h
    rw [he] at this
    omega
  · exact he

theorem send_bound (s : ℕ) : (both s).card ≤ a (s+1) + (stopped s).card := by
  have h : (both s \ stopped s).card ≤ a (s+1) := by
    apply card_le_card_of_injOn send
    · intro k hk
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hk
      have hn' : ¬(blocked k ∧ blocked (s-k)) := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      obtain ⟨hi,hp,hs,h1,h2⟩ := mem_filter.mp hi
      rw [mem_Ico] at hi
      unfold send
      split
      · rename_i he
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by rwa [he],?_⟩
        rwa [Nat.add_sub_add_right]
      · rename_i he
        have hm : intervalCount (s-k+1) = intervalCount (s-k) := by
          by_contra h
          exact hn' ⟨blocked_of_change hi.1 h1 he,blocked_of_change (by omega) h2 h⟩
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp,?_⟩
        rwa [show s+1-k=s-k+1 by omega,hm]
    · intro i hi j hj he
      exact send_inj (mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.2.2.1
        (mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.2.2.1 he
  rw [card_sdiff_of_subset (by exact filter_subset _ _ : stopped s ⊆ both s)] at h
  omega

theorem shift_five {s : ℕ} (hs : s%6 = 5) : (both s).card ≤ a (s+1) := by
  simpa [no_stopped hs] using send_bound s


end
end A239430.Record
