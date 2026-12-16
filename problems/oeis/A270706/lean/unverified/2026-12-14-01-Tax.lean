import Minor
namespace A270706.Fine
open Finset Real
noncomputable section

def tax (ε : ℝ) (n q : ℕ) :=
  |coeffMean n q| * ((q:ℝ)/rad q)^(1/40:ℝ) / (q:ℝ)^ε

lemma tax_nonneg (ε : ℝ) (n q : ℕ) : 0 ≤ tax ε n q := by
  unfold tax; positivity

lemma tax_zero (ε : ℝ) (n : ℕ) : tax ε n 0 = 0 := by simp [tax,coeffMean]

lemma tax_mult (ε : ℝ) (n : ℕ) : multi (tax ε n) := by
  constructor
  · simp [tax,rad,(coeffMean_mult n).1]
  intro a b hc
  by_cases ha : a = 0
  · simp [ha,tax_zero]
  by_cases hb : b = 0
  · simp [hb,tax_zero]
  rw [tax,tax,tax,rad_mult (by omega) (by omega) hc,(coeffMean_mult n).2 a b hc,
    abs_mul,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm,Real.mul_rpow (by positivity)
    (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  ring

def decayR : ℝ := 1/(2:ℝ)^(1/20:ℝ)
def lump : ℝ := 16 * ∑' i : ℕ, decayR^i

lemma decay_ok : 0 ≤ decayR ∧ decayR < 1 := by
  unfold decayR
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (Real.one_lt_rpow (by norm_num) (by norm_num))⟩

lemma lump_pos : 0 ≤ lump := mul_nonneg (by norm_num)
  (tsum_nonneg fun i => pow_nonneg decay_ok.1 _)

lemma decay_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p:ℝ)^k)^(1/40:ℝ) ≤ decayR^k * ((p:ℝ)^k)^(1/10:ℝ) := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : 1 ≤ (p:ℝ)^k := one_le_pow₀ (by linarith)
  rw [decayR,div_pow,one_pow,←Real.rpow_mul_natCast (by norm_num),
      mul_comm (1/20:ℝ),Real.rpow_natCast_mul (by norm_num),div_mul_eq_mul_div,one_mul,
      le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (pow_le_pow_left₀ (by norm_num) h1 k) (by norm_num : (0:ℝ) ≤ 1/20)) (by positivity))
  rw [←Real.rpow_add (by linarith : 0 < (p:ℝ)^k)]
  exact Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)

lemma tax_pp {ε : ℝ} (he : 0 < ε) {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    tax ε n (p^(k+1)) ≤ 16*decayR^k ∧
    (¬ p ∣ discr n → tax ε n (p^(k+1)) ≤ 16*decayR^k/(p:ℝ)^(1+ε)) := by
  have hp0 := hp.pos
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp0
  have h2 : 1 ≤ (p:ℝ)^k := one_le_pow₀ h1
  have hd := pow_nonneg decay_ok.1 k
  rw [tax,rad_pp hp,Nat.cast_pow,pow_succ (p:ℝ),mul_div_cancel_right₀ _ (by positivity)]
  constructor
  · apply (div_le_self (by positivity) (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le h2 h1) he.le)).trans
    apply le_trans (mul_le_mul (coarse_bound hp n k).2 (decay_le hp k) (by positivity) (by positivity))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    gcongr
    omega
  intro hg
  rw [Real.rpow_add (by positivity),Real.rpow_one,←div_div]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (Real.rpow_le_rpow (by positivity)
    (le_mul_of_one_le_left (by positivity) h2) he.le)
  · apply le_trans (mul_le_mul (simple_bound hp hg k) (decay_le hp k) (by positivity) (by positivity))
    rw [pow_succ,div_mul_eq_mul_div,←div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity),←mul_assoc]
    exact mul_le_mul (by linarith) (Real.rpow_le_self_of_one_le h2 (by norm_num)) (by positivity)
      (by positivity)

def fudge (n p : ℕ) := if p ∣ discr n then 1+lump else 1
def barrier (ε : ℝ) (p : ℕ) := 1/(p:ℝ)^(1+ε)

lemma exponent_cost (k : ℕ) : ∑ i ∈ range k, 16*decayR^i ≤ lump := by
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one decay_ok.1 decay_ok.2).sum_le_tsum
    _ (fun i _ => pow_nonneg decay_ok.1 _)) (by norm_num)

lemma pp_mass {ε : ℝ} (he : 0 < ε) {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    mass (tax ε n) (p^k) ≤ fudge n p * Real.exp (lump * barrier ε p) := by
  rw [mass,Nat.sum_divisors_prime_pow hp,sum_range_succ',pow_zero,(tax_mult ε n).1]
  have hl := lump_pos
  have h₀ : 0 ≤ barrier ε p := by unfold barrier; positivity
  unfold fudge
  split
  · apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity)))
    rw [add_comm]
    exact add_le_add le_rfl ((sum_le_sum fun i _ => (tax_pp he hp n i).1).trans (exponent_cost k))
  rename_i hg
  rw [one_mul]
  apply le_trans _ (Real.add_one_le_exp _)
  apply add_le_add_left
  apply le_trans (sum_le_sum fun i _ => (tax_pp he hp n i).2 hg)
  rw [←sum_div,barrier,mul_one_div]
  exact div_le_div_of_nonneg_right (exponent_cost k) (by positivity)

lemma tax_product {ε : ℝ} (he : 0 < ε) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    mass (tax ε n) m ≤ ∏ p ∈ m.primeFactors, (fudge n p * Real.exp (lump * barrier ε p)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · simp [mass,h1,(tax_mult ε n).1]
    obtain ⟨p,k,r,hp,hc,rfl,_⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hp0 := hp.pos
    have hl := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    have hpr : p ∉ r.primeFactors :=
      fun h => hp.coprime_iff_not_dvd.mp hc (Nat.mem_primeFactors.mp h).2.1
    rw [Nat.primeFactors_mul (by positivity) hr.ne',Nat.primeFactors_prime_pow (by omega) hp,
      singleton_union,prod_insert hpr,mass_pow (tax_mult ε n) hp hc hr]
    have ha (m : ℕ) : 0 ≤ mass (tax ε n) m := sum_nonneg fun i _ => tax_nonneg _ _ _
    exact mul_le_mul (pp_mass he hp n (k+1)) (ih r (lt_mul_of_one_lt_left hr hl) hr)
      (ha r) ((ha _).trans (pp_mass he hp n (k+1)))


lemma fudge_bound (n m : ℕ) :
    ∏ p ∈ m.primeFactors, fudge n p ≤ (1+lump)^(discr n).primeFactors.card := by
  have ht : (m.primeFactors.filter (· ∣ discr n)) ⊆ (discr n).primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,by unfold discr;positivity⟩
  have hl := lump_pos
  have he : ∏ p ∈ m.primeFactors, fudge n p =
      ∏ _p ∈ m.primeFactors.filter (· ∣ discr n), (1+lump) := by rw [prod_filter];rfl
  rw [he,prod_const]
  exact pow_le_pow_right₀ (by linarith) (card_le_card ht)

theorem tax_bound {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n K : ℕ), 0 < K →
    ∑ q ∈ Icc 1 K, tax ε n q ≤ A*(discr n:ℝ)^ε := by
  have hl := lump_pos
  obtain ⟨C,hC,hb⟩ := abundance (by linarith : 1 ≤ 1+lump) he
  have hc : 0 < C := by linarith
  have hs : Summable (barrier ε) := Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine ⟨C*Real.exp (lump*∑' p, barrier ε p),by positivity,fun n K hk => ?_⟩
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm K
  have hsub : Icc 1 K ⊆ m.divisors :=
    fun q hq => Nat.mem_divisors.mpr ⟨hd _ hq,hm.ne'⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => tax_nonneg ε n q)).trans
  apply (tax_product he n hm).trans
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum,mul_right_comm C]
  have h0 : 0 < discr n := by unfold discr; positivity
  exact mul_le_mul ((fudge_bound n m).trans (hb _ h0))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _
      (by intros; unfold barrier; positivity)) hl)) (by positivity) (by positivity)

def thin (q : ℕ) : Prop := (rad q:ℝ) < (q:ℝ)^(99/100:ℝ)

lemma thin_large {q B : ℕ} (h : thin q) (hb : 0 < B) (hq : B ≤ q) :
    (B:ℝ)^(1/4000:ℝ) ≤ ((q:ℝ)/rad q)^(1/40:ℝ) := by
  have hp := hb.trans_le hq
  have hr := rad_pos q
  have hc : (q:ℝ)^(1/100:ℝ) * (q:ℝ)^(99/100:ℝ) = q := by
    rw [←Real.rpow_add (by positivity),show (1/100:ℝ)+99/100=1 by norm_num, Real.rpow_one]
  rw [show (1/4000:ℝ) = 1/100*(1/40) by norm_num,Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  rw [le_div_iff₀ (by positivity),←hc] -- only the right side contains q outside rad
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq)
    (by norm_num)) (le_of_lt h) (by positivity) (by positivity)


theorem thin_bound {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n B K : ℕ), 0 < B → 0 < K →
      ∀ v ⊆ Icc B K, (∀ q ∈ v, thin q) →
      |∑ q ∈ v, coeffMean n q| * (B:ℝ)^(1/4000:ℝ) ≤
        A*(discr n:ℝ)^ε*(K:ℝ)^ε := by
  obtain ⟨A,ha,ht⟩ := tax_bound he
  refine ⟨A,ha,fun n B K hb hk v hv h => ?_⟩
  have hs := hv.trans (Icc_subset_Icc hb le_rfl)
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (ht n K hk) (by positivity))
  rw [sum_mul,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ =>
    mul_nonneg (tax_nonneg ε n q) (by positivity : 0 ≤ (K:ℝ)^ε)))
  apply sum_le_sum
  intro q hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hv hq)
  have hp := hb.trans_le h1
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (show (q:ℝ) ≤ K by exact_mod_cast h2) he.le) (tax_nonneg ε n q))
  rw [tax,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (thin_large (h _ hq) hb h1) (abs_nonneg _)

end
end A270706.Fine
