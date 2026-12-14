import Energy
namespace A270706
open Finset Filter
open scoped Topology
noncomputable section

def charSum (d : ℕ) : ℤ :=
  if d%8 = 0 ∨ d%8 = 7 then 0 else if 3 ≤ d%8 ∧ d%8 ≤ 4 then 2 else 1

lemma charSum_step (d : ℕ) : charSum (d+1) = charSum d + chi (d+1) := by
  have h : ∀ x : Fin 8, charSum (x.val+1) = charSum x.val + chi (x.val+1) := by decide
  have he := h ⟨d%8,by omega⟩
  unfold charSum chi at he ⊢
  simpa only [Nat.mod_add_mod,Nat.mod_mod] using he

lemma charSum_bds (d : ℕ) : 0 ≤ (charSum d:ℝ) ∧ (charSum d:ℝ) ≤ 2 := by
  unfold charSum
  split_ifs <;> norm_num

def remainder (d : ℕ) : ℝ := charSum d / ((d:ℝ)+1)
def balance (d : ℕ) : ℝ := mainWeight 1 d - remainder d

lemma weight_succ (d : ℕ) :
    mainWeight 1 (d+1) = mainWeight 1 d + (chi (d+1):ℝ)/(d+1) := by
  have hh (n : ℕ) : denoms 1 n = Icc 1 n := by ext; simp [denoms]
  simp only [mainWeight,hh]
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  rfl

lemma balance_step (d : ℕ) : balance (d+1) = balance d +
    (charSum (d+1):ℝ) * (1/((d:ℝ)+1)-1/(d+1+1)) := by
  unfold balance remainder
  rw [weight_succ,charSum_step]
  push_cast
  ring

lemma recip_drop (d : ℕ) : 0 ≤ 1/((d:ℝ)+1)-1/(d+1+1) := by
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma balance_mono : Monotone balance := by
  refine monotone_nat_of_le_succ fun d => ?_
  rw [balance_step]
  exact le_add_of_nonneg_right (mul_nonneg (charSum_bds _).1 (recip_drop _))

lemma balance_upper (d : ℕ) : balance d ≤ 2-2/((d:ℝ)+1) := by
  induction d with
  | zero => simp [balance,remainder,charSum,mainWeight,denoms]
  | succ d ih =>
    rw [balance_step]
    push_cast
    have he := mul_le_mul_of_nonneg_right (charSum_bds (d+1)).2 (recip_drop d)
    simp only [div_eq_mul_inv] at he ih ⊢
    linarith


lemma weight_one_limit : ∃ c : ℝ, 0 < c ∧ Tendsto (mainWeight 1) atTop (𝓝 c) := by
  have hb : BddAbove (Set.range balance) := by
    refine ⟨2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (balance_upper n).trans (sub_le_self _ (by positivity))
  have hr : Tendsto remainder atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => 2 * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => div_nonneg (charSum_bds n).1 (by positivity)) ?_
    intro n
    simp only [remainder,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (charSum_bds n).2 (by positivity)
  refine ⟨⨆ i, balance i, ?_,?_⟩
  · apply lt_of_lt_of_le _ (le_ciSup hb 1)
    rw [show (1:ℕ) = 0+1 from rfl,balance_step]
    norm_num [balance,mainWeight,denoms,remainder,charSum]
  · simpa [balance] using (tendsto_atTop_ciSup balance_mono hb).add hr


lemma den_prime {p : ℕ} (hp : p.Prime) (P D q : ℕ) :
    q ∈ denoms (p*P) D ↔ q ∈ denoms P D ∧ ¬ p ∣ q := by
  simp only [mem_den, Nat.coprime_mul_iff_right,←hp.coprime_iff_not_dvd]
  rw [Nat.coprime_comm (m := p) (n := q)]
  tauto

lemma weight_remove {p P : ℕ} (hp : p.Prime) (hpP : ¬ p ∣ P) (D : ℕ) :
    mainWeight (p*P) D = mainWeight P D - ((chi p:ℝ)/p)*mainWeight P (D/p) := by
  have hs : denoms (p*P) D ⊆ denoms P D := fun q hq => ((den_prime hp P D q).mp hq).1
  have hd (q : ℕ) : q ∈ denoms P D \ denoms (p*P) D ↔ q ∈ denoms P D ∧ p ∣ q := by
    rw [Finset.mem_sdiff,den_prime hp]
    tauto
  have hc := hp.coprime_iff_not_dvd.mpr hpP
  have he (q : ℕ) : q ∈ denoms P (D/p) ↔ p*q ∈ denoms P D \ denoms (p*P) D := by
    rw [hd,mem_den,mem_den,Nat.coprime_mul_iff_left,Nat.le_div_iff_mul_le hp.pos,mul_comm q p]
    simp [Nat.mul_pos_iff_of_pos_left hp.pos]
    exact fun _ _ _ => hc
  unfold mainWeight
  rw [eq_sub_iff_add_eq,add_comm,←eq_sub_iff_add_eq,← sum_sdiff_eq_sub hs,mul_sum]
  apply sum_bij (fun q _ => p*q) (fun q hq => (he q).mp hq)
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro q hq
    obtain ⟨k,rfl⟩ := ((hd q).mp hq).2
    exact ⟨k,(he k).mpr hq,rfl⟩
  · intro q _
    rw [chi_mul]
    push_cast
    ring


lemma div_grows {p : ℕ} (hp : 0 < p) :
    Tendsto (fun d : ℕ => d/p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b*p)] with d hd
  exact (Nat.le_div_iff_mul_le hp).mpr hd

theorem weight_limit (P : ℕ) (hP : 0 < P) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (mainWeight P) atTop (𝓝 c) := by
  induction P using Nat.recOnPrimePow with
  | zero => omega
  | one => exact weight_one_limit
  | prime_pow_mul a p n hp hpa hn ih =>
    have e : mainWeight (p^n*a) = mainWeight (p*a) := by
      funext D
      have e' : denoms (p^n*a) D = denoms (p*a) D := by
        ext u
        simp only [mem_den,Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff hn]
      unfold mainWeight
      rw [e']
    rw [e]
    obtain ⟨c,hc,hl⟩ := ih (Nat.pos_of_mul_pos_left hP)
    have hh : ((chi p:ℝ)/p) < 1 := by
      have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      rw [div_lt_one (by linarith : 0 < (p:ℝ))]
      exact ((le_abs_self _).trans (chi_abs p)).trans_lt hp'
    refine ⟨c - ((chi p:ℝ)/p)*c,sub_pos.mpr (mul_lt_of_lt_one_left hc hh),?_⟩
    rw [show mainWeight (p*a) = fun D => _ from funext (weight_remove hp hpa)]
    exact hl.sub ((hl.comp (div_grows hp.pos)).const_mul _)


theorem harmonic_weight_bounds {P : ℕ} (hP : 0 < P) :
    ∃ (w C : ℝ) (T : ℕ), 0 < w ∧ 0 < C ∧
    (∀ d, |mainWeight P d| ≤ C) ∧
    ∀ d ≥ T, w ≤ mainWeight P d ∧ |mainWeight P d| ≤ 4*w := by
  obtain ⟨c,hc,hl⟩ := weight_limit P hP
  obtain ⟨C,hC⟩ := hl.abs.bddAbove_range
  have hi := hl.abs.eventually_lt_const (show |c| < 2*c by rw [abs_of_pos hc]; linarith)
  have lo := hl.eventually_const_lt (show c/2 < c by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (lo.and hi)
  have ht := (hT T le_rfl).1
  have hcc (d) : |mainWeight P d| ≤ C := hC (Set.mem_range_self d)
  refine ⟨c/2,C,T,by positivity,?_,hcc,fun d hd => ⟨(hT d hd).1.le,?_⟩⟩
  · linarith [hcc T,le_abs_self (mainWeight P T)]
  · linarith [(hT d hd).2]

end
end A270706
