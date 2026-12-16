import Tax
namespace A270706.Fine
open Finset Real
open A270706.Moment (avg cycles avg_crt avg_abs avg_mul avg_const avg_dvd zero_pp coeff_cycle box mem_box coprime_unique)
open scoped Pointwise
noncomputable section

lemma interpolate {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (h1 : a ≤ 16/p) (h2 : a ≤ 16/q^(1/10:ℝ)) :
    a * p^(199/200:ℝ) * q^(1/2000:ℝ) ≤ 16 := by
  have h := mul_le_mul
    (Real.rpow_le_rpow (mul_nonneg ha hp.le) ((le_div_iff₀ hp).mp h1) (by norm_num : (0:ℝ) ≤ 199/200))
    (Real.rpow_le_rpow (mul_nonneg ha (by positivity))
      ((le_div_iff₀ (by positivity)).mp h2) (by norm_num : (0:ℝ) ≤ 1/200))
    (by positivity) (by positivity)
  have h3 (b : ℝ) (hb : 0 ≤ b) : b^(199/200:ℝ)*b^(1/200:ℝ) = b := by
    rw [←Real.rpow_add' hb (by norm_num),show (199/200:ℝ)+1/200=1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow ha hp.le,Real.mul_rpow ha (by positivity),
      ←Real.rpow_mul hq.le,show (1/10:ℝ)*(1/200)=1/2000 by norm_num,h3 _ (by norm_num)] at h
  apply le_trans _ h
  apply le_of_eq
  conv_lhs => lhs; lhs; rw [←h3 a ha]
  ring

def boost (q : ℕ) := (rad q:ℝ)^(49/100:ℝ)
def gain (q : ℕ) := 16/(q:ℝ)^(1/2000:ℝ)
def raised (n q : ℕ) := boost q * coeffMean n q

lemma gain_nonneg (q : ℕ) : 0 ≤ gain q := by unfold gain; positivity
lemma boost_nonneg (q : ℕ) : 0 ≤ boost q := by unfold boost; positivity

lemma raised_pp {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    |raised n (p^(k+1))| ≤ gain (p^(k+1)) / (p:ℝ)^(101/200:ℝ) := by
  have hp0 := hp.pos
  have hx : 0 < (p:ℝ)^(k+1) := by positivity
  rw [raised,abs_mul,abs_of_nonneg (boost_nonneg _),boost,rad_pp hp,gain,Nat.cast_pow,
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  obtain ⟨h1,h2⟩ := coarse_bound hp n k
  apply le_trans _ (interpolate (by positivity) hx (abs_nonneg _) h1 h2)
  rw [show (p:ℝ)^(199/200:ℝ) = (p:ℝ)^(49/100:ℝ)*(p:ℝ)^(101/200:ℝ) by
    rw [←Real.rpow_add (by positivity)]; norm_num]
  exact le_of_eq (by ring)

lemma raised_one (n : ℕ) : raised n 1 = 1 := by
  simp [raised,boost,rad,(coeffMean_mult n).1]

lemma raised_multi (n : ℕ) : multi (raised n) := by
  refine ⟨raised_one n,?_⟩
  intro a b hc
  unfold raised boost
  by_cases ha : a = 0
  · simp [ha,coeffMean]
  by_cases hb : b = 0
  · simp [hb,coeffMean]
  rw [(coeffMean_mult n).2 a b hc,rad_mult (by omega) (by omega) hc,Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
  ring
lemma raised_cycle (q : ℕ) : cycles q (fun n => raised n q) := by
  intro a b h
  exact congrArg (boost q * ·) (coeff_cycle q h)

lemma raised_zero {p : ℕ} (hp : p.Prime) (k : ℕ) :
    avg (p^(k+1)) (fun n => raised n (p^(k+1))) = 0 := by
  simp only [raised,avg_mul,zero_pp hp,mul_zero]

def tensor {s : ℕ} (u : Fin s → ℕ) (n : ℕ) := ∏ i, raised n (u i)
def moment (s m : ℕ) : ℝ := ∑ u ∈ box s m, |avg m (tensor u)|

lemma tensor_cycle {s m : ℕ} {u : Fin s → ℕ} (h : u ∈ box s m) :
    cycles m (tensor u) := by
  intro a b he
  apply prod_congr rfl
  intro i _
  exact raised_cycle _ (he.of_dvd (Nat.mem_divisors.mp (mem_box.mp h i)).1)

lemma tensor_one {s : ℕ} (n : ℕ) : tensor (fun _ : Fin s => 1) n = 1 := by
  simp [tensor,raised_one]

lemma moment_one (s : ℕ) : moment s 1 = 1 := by
  have h : box s 1 = {fun _ => 1} := by
    ext; simp [mem_box,funext_iff]
  simp [moment,h,avg,tensor_one]

lemma moment_nonneg (s m : ℕ) : 0 ≤ moment s m := sum_nonneg fun _ _ => abs_nonneg _

lemma moment_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (s : ℕ) :
    moment s (a*b) = moment s a * moment s b := by
  unfold moment
  rw [sum_mul_sum,←sum_product']
  symm
  apply sum_bij (fun w _ i => w.1 i * w.2 i)
  · rintro ⟨u,v⟩ hw
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    apply mem_box.mpr
    intro i
    rw [Nat.divisors_mul]
    exact mem_mul.mpr ⟨_,mem_box.mp h1 i,_,mem_box.mp h2 i,rfl⟩
  · rintro ⟨u,v⟩ hw ⟨x,y⟩ hz he
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    obtain ⟨h3,h4⟩ := mem_product.mp hz
    have hu (i) := (Nat.mem_divisors.mp (mem_box.mp h1 i)).1
    have hv (i) := (Nat.mem_divisors.mp (mem_box.mp h2 i)).1
    have hx (i) := (Nat.mem_divisors.mp (mem_box.mp h3 i)).1
    have hy (i) := (Nat.mem_divisors.mp (mem_box.mp h4 i)).1
    have hh (i : Fin s) : u i * v i = x i * y i := congrFun he i
    have ht : u = x := funext fun i => coprime_unique hc (hu i) (hv i) (hx i) (hy i) (hh i)
    subst x
    exact Prod.ext rfl (funext fun i => Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_dvd_of_pos (hu i) ha) (hh i))
  · intro w hw
    have he (i : Fin s) : ∃ x ∈ a.divisors, ∃ y ∈ b.divisors, x*y = w i := by
      apply mem_mul.mp
      rw [←Nat.divisors_mul]
      exact mem_box.mp hw i
    choose x hx y hy h using he
    exact ⟨(x,y),mem_product.mpr ⟨mem_box.mpr hx,mem_box.mpr hy⟩,funext h⟩
  · rintro ⟨u,v⟩ hw
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    have he : tensor (fun i => u i*v i) = fun n => tensor u n * tensor v n := by
      funext n
      rw [tensor,tensor,tensor,←prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      exact (raised_multi n).2 _ _
        ((hc.of_dvd_left (Nat.mem_divisors.mp (mem_box.mp h1 i)).1).of_dvd_right
          (Nat.mem_divisors.mp (mem_box.mp h2 i)).1)
    dsimp only
    rw [he,avg_crt ha hb hc (tensor_cycle h1) (tensor_cycle h2),abs_mul]

def damp (p : ℕ) := 1/(p:ℝ)^(101/200:ℝ)
def rateP (p : ℕ) := 1/(p:ℝ)^(101/100:ℝ)
lemma damp_sq {p : ℕ} (hp : 0 < p) : damp p * damp p = rateP p := by
  unfold damp rateP
  rw [div_mul_div_comm,one_mul,←Real.rpow_add (by positivity),show (101/200:ℝ)+101/200=101/100 by norm_num]

lemma raised_bound {p q m : ℕ} (hp : p.Prime) (hd : q ∣ p^m) (n : ℕ) (h : q ≠ 1) :
    |raised n q| ≤ gain q * damp p := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases k with
  | zero => simp at h
  | succ k =>
    simpa [damp,div_eq_mul_inv] using raised_pp hp n k

lemma raised_le {p q m : ℕ} (hp : p.Prime) (hd : q ∣ p^m) (n : ℕ) :
    |raised n q| ≤ gain q := by
  by_cases h : q=1
  · rw [h,raised_one]
    norm_num [gain]
  apply (raised_bound hp hd n h).trans
  apply mul_le_of_le_one_right (gain_nonneg _)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  exact div_le_self zero_le_one (Real.one_le_rpow hp' (by norm_num))

lemma tensor_double {s p m : ℕ} (hp : p.Prime) {u : Fin s → ℕ} (hu : u ∈ box s (p^m))
    {i j : Fin s} (hi : u i ≠ 1) (hj : u j ≠ 1) (he : i ≠ j) (n : ℕ) :
    |tensor u n| ≤ (∏ a, gain (u a))*rateP p := by
  have hd (a) := (Nat.mem_divisors.mp (mem_box.mp hu a)).1
  let t (i a : Fin s) := if i=a then damp p else 1
  have ht (i : Fin s) : ∏ a, t i a = damp p := by simp [t]
  have e : rateP p = (∏ a, t i a)*(∏ a, t j a) := by rw [ht,ht,damp_sq hp.pos]
  rw [e]
  rw [tensor,Finset.abs_prod,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro a ha
  by_cases h1 : i=a
  · subst a
    simpa [t,he.symm] using raised_bound hp (hd i) n hi
  by_cases h2 : j=a
  · subst a
    simpa [t,he] using raised_bound hp (hd j) n hj
  simpa [t,h1,h2] using raised_le hp (hd a) n

lemma tensor_single {s p m : ℕ} (hp : p.Prime) {u : Fin s → ℕ} (hu : u ∈ box s (p^m))
    (i : Fin s) (hi : u i ≠ 1) (h : ∀ j : Fin s, i ≠ j → u j = 1) :
    avg (p^m) (tensor u) = 0 := by
  have he : tensor u = fun n => raised n (u i) := by
    funext n
    rw [tensor,prod_eq_single i]
    · intro j _ hji; rw [h j hji.symm,raised_one]
    · simp
  have hd := (Nat.mem_divisors.mp (mem_box.mp hu i)).1
  have hp0 := hp.pos
  rw [he,avg_dvd (raised_cycle _) (by positivity) hd]
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases k with
  | zero => simp [hk] at hi
  | succ k => rw [hk]; exact raised_zero hp k

lemma local_estimate {s p m : ℕ} (hp : p.Prime) {u : Fin s → ℕ} (hu : u ∈ box s (p^m))
    (hne : u ≠ fun _ => 1) :
    |avg (p^m) (tensor u)| ≤ (∏ a, gain (u a))*rateP p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h0 := hp.pos
  by_cases h : ∀ j : Fin s, i ≠ j → u j = 1
  · rw [tensor_single hp hu i hi h,abs_zero]
    exact mul_nonneg (prod_nonneg fun _ _ => gain_nonneg _) (by unfold rateP; positivity)
  push Not at h
  obtain ⟨j,he,hj⟩ := h
  exact avg_abs (by positivity) (tensor_double hp hu hi hj he)

def ratio := 1/(2:ℝ)^(1/2000:ℝ)
def primeCost := 16*∑' k : ℕ, ratio^k

lemma ratio_ok : 0 ≤ ratio ∧ ratio < 1 := by
  unfold ratio
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (Real.one_lt_rpow (by norm_num) (by norm_num))⟩

lemma primeCost_pos : 0 ≤ primeCost :=
  mul_nonneg (by norm_num) (tsum_nonneg fun i => pow_nonneg ratio_ok.1 i)

lemma gain_sum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ q ∈ (p^m).divisors, gain q ≤ primeCost := by
  rw [Nat.sum_divisors_prime_pow hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one ratio_ok.1 ratio_ok.2).sum_le_tsum (range (m+1))
      (fun i _ => pow_nonneg ratio_ok.1 i)) (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [ratio,div_pow,one_pow,mul_one_div,gain,Nat.cast_pow]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num),mul_comm (1/2000:ℝ),Real.rpow_natCast_mul (by norm_num)]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  gcongr
  exact_mod_cast hp.two_le

lemma prime_bound {p : ℕ} (hp : p.Prime) (s m : ℕ) :
    moment s (p^m) ≤ 1+primeCost^s*rateP p := by
  have hp0 := hp.pos
  let t : Fin s → ℕ := fun _ => 1
  have ht : t ∈ box s (p^m) := mem_box.mpr fun i =>
    Nat.mem_divisors.mpr ⟨one_dvd _,(pow_pos hp0 _).ne'⟩
  have he : avg (p^m) (tensor t) = 1 := by
    rw [show tensor t = fun _ => 1 by funext n; exact tensor_one n]
    exact avg_const (by positivity) _
  have hs : ∑ u ∈ box s (p^m), (∏ a, gain (u a)) = (∑ q ∈ (p^m).divisors, gain q)^s :=
    (sum_pow' _ gain s).symm
  rw [moment,←add_sum_erase _ _ ht,he,abs_one]
  apply add_le_add_right
  apply (sum_le_sum fun u hu => local_estimate hp (mem_erase.mp hu).2 (mem_erase.mp hu).1).trans
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold rateP; positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by
    intros; exact prod_nonneg fun i _ => gain_nonneg _))
  rw [hs]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => gain_nonneg _) (gain_sum hp m) _

lemma moment_factor {m : ℕ} (hm : 0 < m) (s : ℕ) :
    moment s m ≤ ∏ p ∈ m.primeFactors, (1+primeCost^s*rateP p) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · simp [h1,moment_one]
    obtain ⟨p,k,r,hp,hc,rfl,_⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hp' : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
    have hp0 : 0 < p^(k+1) := by omega
    have hpr : p ∉ r.primeFactors :=
      fun h => hp.coprime_iff_not_dvd.mp hc (Nat.mem_primeFactors.mp h).2.1
    rw [moment_mul hp0 hr (hc.pow_left _),Nat.primeFactors_mul hp0.ne' hr.ne',
      Nat.primeFactors_prime_pow (by omega) hp,singleton_union,prod_insert hpr]
    exact mul_le_mul (prime_bound hp _ _) (ih r (lt_mul_of_one_lt_left hr hp') hr)
      (moment_nonneg ..) ((moment_nonneg ..).trans (prime_bound hp s (k+1)))

def constant (s : ℕ) := Real.exp (primeCost^s * ∑' i : ℕ, rateP i)

theorem moment_bound {m : ℕ} (hm : 0 < m) (s : ℕ) : moment s m ≤ constant s := by
  have ht : Summable rateP := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hn (p) : 0 ≤ rateP p := by unfold rateP; positivity
  have hc := primeCost_pos
  apply (moment_factor hm s).trans
  calc
    _ ≤ ∏ p ∈ m.primeFactors, Real.exp (primeCost^s*rateP p) := by
      apply prod_le_prod
      · intro p _; have := hn p; positivity
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [←Real.exp_sum,←mul_sum,constant,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ (fun i _ => hn i)) (by positivity)

end
end A270706.Fine
