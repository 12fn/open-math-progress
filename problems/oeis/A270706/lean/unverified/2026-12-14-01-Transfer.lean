import Band
namespace A270706.Fourier
open Finset
open A270706.Moment (avg box mem_box simple simple_cycle)
open A270706.Fine (constant thin tensor simple_ave moment_bound push)
noncomputable section

lemma translated (E : Finset ℕ) (a : ℝ) :
    ‖∑ n ∈ E.image Nat.succ, wave (a*n)‖^2 = ‖∑ n ∈ E, wave (a*n)‖^2 := by
  apply Complex.ofReal_injective
  rw [wave_sq,wave_sq]
  simp only [sum_image (Nat.succ_injective.injOn),Nat.cast_succ,mul_add,mul_one,
    add_sub_add_right_eq_sub]

lemma dual {D N : ℕ} (hN : 0 < N) (hD : D^2 ≤ N)
    {E : Finset ℕ} (he : E ⊆ range N) :
    ∑ w ∈ pool D, ‖∑ n ∈ E, wave (phase 1 w * n)‖^2 ≤ 9*(N:ℝ)*E.card := by
  have hs : E.image Nat.succ ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp (he hj)⟩
  have h : ∑ w ∈ freqs 1 D, ‖∑ n ∈ E.image Nat.succ, wave (phase 1 w*n)‖^2 ≤
      8*(N:ℝ)*(E.image Nat.succ).card :=
    Auxiliary.general_large_sieve (freqs 1 D) N hN _ hs (phase 1)
      (fun _ hw => phase_bounds hw) (fun _ hu _ hv hn => phase_separated hD hu hv hn)
  simp only [translated,card_image_of_injective _ Nat.succ_injective] at h
  rw [pool,sum_insert (outside D)]
  simp only [zero_phase,zero_mul,wave_zero,sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast]
  have hh : (E.card:ℝ) ≤ N := by exact_mod_cast (card_le_card he).trans_eq (card_range _)
  nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (E.card:ℝ))]

lemma transfer {D N m : ℕ} (hN : 0 < N) (hD : D^2 ≤ N)
    (hm : 0 < m) (hd : ∀ d ∈ Icc 1 D, d ∣ m)
    {E : Finset ℕ} (he : E ⊆ range N)
    {f : ℕ → ℝ} (h : band D (fun n => (f n:ℂ))) :
    (∑ n ∈ E, f n)^2 ≤ avg m (fun n => f n ^ 2) * (9*(N:ℝ)*E.card) := by
  obtain ⟨b,hb⟩ := h
  rw [parseval hm hd f hb,←sq_abs,←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sum]
  simp_rw [hb]
  rw [sum_comm]
  simp_rw [←mul_sum]
  let g := fun w => ∑ n ∈ E, wave (phase 1 w*n)
  have h0 : ‖∑ w ∈ pool D, b w*g w‖ ≤ ∑ w ∈ pool D, ‖b w‖*‖g w‖ := by
    simpa only [norm_mul] using norm_sum_le (pool D) (fun w => b w * g w)
  exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans
    ((sum_mul_sq_le_sq_mul_sq (pool D) (fun w => ‖b w‖) (fun w => ‖g w‖)).trans
      (mul_le_mul_of_nonneg_left (dual hN hD he) (by positivity)))


lemma band_pow {B H : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (k : ℕ) :
    band (H^k) (fun n => ((∑ q ∈ v, coeffMean n q)^k:ℝ)) := by
  let U : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => v)
  simp_rw [sum_pow', Complex.ofReal_sum]
  apply band_sum U (fun u n => (simple u n:ℂ))
  intro u hu
  have h (i : Fin k) := mem_Icc.mp (hv (Fintype.mem_piFinset.mp hu i))
  have hp : 0 < ∏ i, u i := prod_pos fun i _ => hB.trans_le (h i).1
  have hl : ∏ i, u i ≤ H^k := by
    simpa using (prod_le_prod' (s := univ) (f := u) (g := fun _ => H) (fun i _ => (h i).2))
  apply periodic hp hl
  exact simple_cycle (mem_box.mpr fun i =>
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem _ (mem_univ i),hp.ne'⟩)

lemma moment_full {B H m : ℕ} (hB : 0 < B) {v : Finset ℕ} (hm : 0 < m)
    (hd : ∀ d ∈ Icc 1 H, d ∣ m)
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q) (s : ℕ) :
    avg m (fun n => (∑ q ∈ v, coeffMean n q)^s) ≤ constant s / push B^s := by
  let U : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ => v)
  have hx (u : Fin s → ℕ) (hu : u ∈ U) (i : Fin s) : B ≤ u i ∧ u i ≤ H :=
    mem_Icc.mp (hv (Fintype.mem_piFinset.mp hu i))
  have hu : U ⊆ box s m := by
    intro u hu
    exact mem_box.mpr fun i => Nat.mem_divisors.mpr
      ⟨hd _ (mem_Icc.mpr ⟨hB.trans_le (hx u hu i).1,(hx u hu i).2⟩),hm.ne'⟩
  have hb : 0 < push B := by unfold push; positivity
  rw [avg]
  simp_rw [sum_pow']
  rw [sum_comm,sum_div]
  change ∑ u ∈ U, avg m (simple u) ≤ _
  apply le_trans (sum_le_sum (s := U) fun u _ => le_abs_self (avg m (simple u)))
  rw [le_div_iff₀ (by positivity),mul_comm,mul_sum]
  apply le_trans _ (moment_bound hm s)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (f := fun u => |avg m (tensor u)|)
    (fun _ _ _ => abs_nonneg _))
  exact sum_le_sum fun u h => simple_ave hB (fun i => (hx _ h i).1)
    (fun i => ht _ (Fintype.mem_piFinset.mp h i))


theorem rare {B H s N : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q)
    (hs : 4 ∣ s) (hN : 0 < N) (hH : H^s ≤ N)
    {E : Finset ℕ} (he : E ⊆ range N)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ E, r ≤ |∑ q ∈ v, coeffMean n q|) :
    (E.card:ℝ)*r^s ≤ 9*N * constant s / push B^s := by
  obtain ⟨k, rfl⟩ := hs
  rw [show 4*k = (2*k)*2 by ring] at hH ⊢
  rw [pow_mul] at hH
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm (max H (H^(2*k)))
  have h1 := transfer hN hH hm (fun i hi => hd i (Icc_subset_Icc le_rfl (le_max_right ..) hi))
    he (f := fun n => (∑ q ∈ v, coeffMean n q)^(2*k)) (band_pow hB hv _)
  simp_rw [←pow_mul] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (moment_full hB hm (fun i hi => hd i (Icc_subset_Icc le_rfl (le_max_left ..) hi))
      hv ht _) (by positivity))
  have h3 : (E.card:ℝ)*r^(2*k) ≤ ∑ n ∈ E, (∑ q ∈ v, coeffMean n q)^(2*k) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun n hn =>
      (pow_le_pow_left₀ hr (h n hn) (2*k)).trans_eq ((even_two_mul k).pow_abs _)
  by_cases hz : E.card = 0
  · rw [hz,Nat.cast_zero,zero_mul]
    unfold constant push
    positivity
  apply le_of_mul_le_mul_right _ (show 0 < (E.card:ℝ) by positivity)
  have hp := (pow_le_pow_left₀ (by positivity) h3 2).trans h2
  rw [mul_pow,←pow_mul] at hp
  convert hp using 1 <;> ring

end
end A270706.Fourier
