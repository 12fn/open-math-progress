import Lgrid

namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def divWidth (R : ℕ) := Real.exp (logScale R/10+4)

lemma width_ge (R : ℕ) : 2*(R:ℝ) ≤ divWidth R := by
  have hh : 20 ≤ Real.exp 4 := by
    rw [show (4:ℝ) = 4*1 by norm_num,show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.exp_nat_mul]
    exact (show (20:ℝ) ≤ (5/2)^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  rw [divWidth, Real.exp_add]
  have ht := Real.add_one_le_exp (logScale R/10)
  linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos (logScale R/10)).le,
    ht,le_logScale R]

lemma width_upper : ∀ᶠ R : ℕ in atTop, 10000*divWidth R ≤ Real.log (sizeR R) := by
  filter_upwards [log_error (c:=1/2) (by norm_num) (Real.log 10000+4)] with R hr
  have hx := lt_of_lt_of_le (by positivity) (log_size_low R)
  rw [divWidth,← Real.log_le_log_iff (by positivity) hx,
    Real.log_mul (by norm_num) (by positivity),Real.log_exp]
  change _ ≤ logScale R
  linarith [le_logScale R,log_nat_nonneg R,Nat.cast_nonneg (α:=ℝ) R]

end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def strip (R : ℕ) (z : ℝ) (b : ℕ) :=
  (Nat.primesLE (sizeR R)).filter fun r : ℕ =>
    |Real.log b + Real.log r - z| ≤ 20 * divWidth R

lemma strip_sum {R : ℕ} (hr : 1 ≤ R) (hu : logScale R ≤ 5*R)
    (hx : 1 ≤ Real.log (sizeR R)) (z : ℝ) (b : ℕ) :
    ∑ r ∈ strip R z b, logShare r ≤ 100 * divWidth R := by
  have hw0 : 0 < divWidth R := Real.exp_pos _
  let S := strip R z b
  rcases S.eq_empty_or_nonempty with h|h
  · rw [show strip R z b = ∅ from h,sum_empty]; positivity
  let m := S.min' h
  let n := S.max' h
  have hm : m ∈ S := min'_mem _ _
  have hn : n ∈ S := max'_mem _ _
  have hmn : m ≤ n := min'_le _ _ hn
  obtain ⟨hm',hd⟩ := mem_filter.mp hm
  obtain ⟨hn',he⟩ := mem_filter.mp hn
  obtain ⟨hnX,hp⟩ := Nat.mem_primesLE.mp hn'
  have hsub : (Nat.primesLE m).erase m ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase hp)
    exact Nat.mem_primesLE.mpr ⟨hp.trans hmn,hp'⟩
  have hS : S ⊆ Nat.primesLE n \ (Nat.primesLE m).erase m := by
    intro p hp
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_max' _ _ hp,
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩,?_⟩
    intro hh
    exact (mem_erase.mp hh).1 (le_antisymm (Nat.mem_primesLE.mp
      (mem_of_mem_erase hh)).1 (min'_le _ _ hp))
  have hl := logShare_small (Nat.mem_primesLE.mp hm').2.pos m
  have ht := logShare_upper hp.two_le
  rw [← sum_sdiff hsub] at ht
  refine (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => logShare_nn _)).trans ?_
  have hlog := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < n) (Nat.cast_le.mpr hnX)
  have hw := (Real.log_le_log (by positivity : (0:ℝ) < 1 + Real.log n)
    (add_le_add_right hlog 1)).trans (log_add_le hx)
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  unfold logScale at hu
  nlinarith only [ht,hl,hw,hu,(abs_le.mp he).2,(abs_le.mp hd).1,hr',
    width_ge R]
#print axioms strip_sum
end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def Dcap (R : ℕ) := Real.exp (4/5 * logScale R)
noncomputable def stripUnion (R : ℕ) (z : ℝ) (n : ℕ) := n.divisors.biUnion (strip R z)
noncomputable def fewDivs (R : ℕ) :=
  (Icc 1 (sizeR R)).filter fun n : ℕ => (n.divisors.card:ℝ) ≤ Dcap R

lemma sum_share_union (S : Finset ℕ) (F : ℕ → Finset ℕ) :
    ∑ r ∈ S.biUnion F, logShare r ≤ ∑ b ∈ S, ∑ r ∈ F b, logShare r := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have he : (∑ r ∈ F i ∪ s.biUnion F, logShare r) +
        (∑ r ∈ F i ∩ s.biUnion F, logShare r) =
        (∑ r ∈ F i, logShare r) + ∑ r ∈ s.biUnion F, logShare r := sum_union_inter
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => logShare_nn _)).trans
      (he.le.trans (add_le_add_right ih _))

lemma strip_total {R : ℕ} (hr : 1 ≤ R) (hu : logScale R ≤ 5*R)
    (hx : 1 ≤ Real.log (sizeR R)) (z : ℝ) :
    ∑ a ∈ (fewDivs R).sigma (stripUnion R z),
      (a.1:ℝ)⁻¹ * logShare a.2 ≤
    (1+Real.log (sizeR R)) * (Dcap R * (100 * divWidth R)) := by
  have hw0 : 0 < divWidth R := Real.exp_pos _
  have hd : 0 < Dcap R := Real.exp_pos _
  rw [sum_sigma]
  have hn : (∑ n ∈ fewDivs R, (n:ℝ)⁻¹) ≤ 1+Real.log (sizeR R) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (inv_interval _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun n h => ?_
  dsimp only
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_share_union _ _).trans ?_
  refine (sum_le_sum fun b _ => strip_sum hr hu hx z b).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mem_filter.mp h).2 (by positivity)

lemma div_count_le {m n : ℕ} (hm : Squarefree m) (hd : n ∣ m) :
    (n.divisors.card:ℝ) ≤ (2:ℝ)^m.primeFactors.card := by
  have hsub : n.divisors ⊆ m.divisors := fun d h =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans hd,hm.ne_zero⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [Nat.card_divisors hm.ne_zero,Nat.cast_prod,← prod_const]
  apply le_of_eq
  apply prod_congr rfl
  intro q hq
  rw [Nat.factorization_eq_one_of_squarefree hm (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)]
  norm_num
#print axioms strip_total
#print axioms div_count_le
end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open scoped Classical in
noncomputable def balancedRows (R Y : ℕ) (z : ℝ) :=
  (Icc 3 (Y / levelR R ^ 1000)).filter fun m : ℕ =>
    Squarefree m ∧ (2:ℝ)^m.primeFactors.card ≤ Dcap R ∧
    ∃ d : ℕ, d ∣ m ∧ Real.log (sizeR R)/128 ≤ Real.log d ∧
      |Real.log d - z| ≤ 20 * divWidth R

def route (x : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨x.1 / x.2, x.2⟩

lemma route_in {R Y m d r : ℕ} {z : ℝ} (hy : Y ≤ sizeR R)
    (hm : m ∈ balancedRows R Y z) (hd : d ∣ m)
    (hz : |Real.log d - z| ≤ 20 * divWidth R) (hr : r ∈ d.primeFactors) :
    route ⟨m,r⟩ ∈ (fewDivs R).sigma (stripUnion R z) := by
  classical
  obtain ⟨ha,hs,hc,_⟩ := mem_filter.mp hm
  have hmX := ((mem_Icc.mp ha).2.trans (Nat.div_le_self ..)).trans hy
  have dr := Nat.dvd_of_mem_primeFactors hr
  have hrd := dr.trans hd
  have hn := Nat.div_dvd_of_dvd hrd
  have hn0 := Nat.pos_of_dvd_of_pos hn (Nat.pos_of_ne_zero hs.ne_zero)
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hs.ne_zero)
  have hb0 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dr) hd0
  have hp := Nat.prime_of_mem_primeFactors hr
  have hr0 := hp.pos
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hn0,(Nat.div_le_self _ _).trans hmX⟩,(div_count_le hs hn).trans hc⟩,?_⟩
  refine mem_biUnion.mpr ⟨d/r,Nat.mem_divisors.mpr
    ⟨(Nat.dvd_div_iff_mul_dvd hrd).mpr (by rwa [Nat.mul_div_cancel' dr]),hn0.ne'⟩,
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hrd).trans hmX,hp⟩,?_⟩⟩
  change |Real.log ((d/r:ℕ):ℝ) + Real.log r - z| ≤ _
  rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul,Nat.div_mul_cancel dr]
  exact hz

lemma strip_weight {m r : ℕ} (hr : r.Prime) (hd : r ∣ m) :
    (m:ℝ)⁻¹ * Real.log r ≤ ((m/r:ℕ):ℝ)⁻¹ * logShare r := by
  have he := Nat.div_mul_cancel hd
  have h2 := hr.two_le
  have h0 : 0 < r-1 := by omega
  calc
    _ = (((m/r:ℕ):ℝ) * r)⁻¹ * Real.log r := by rw [← Nat.cast_mul,he]
    _ ≤ _ := by
      rw [mul_inv,mul_assoc,inv_mul_eq_div (r:ℝ) (Real.log r),logShare]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (log_nat_nonneg r) (by positivity)
          (Nat.cast_le.mpr (Nat.sub_le ..))) (inv_nonneg.mpr (Nat.cast_nonneg (m/r)))
#print axioms route_in
#print axioms strip_weight
end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma balanced_mass_aux {R Y : ℕ} (hr : 1 ≤ R) (hu : logScale R ≤ 5*R)
    (hx : 1 ≤ Real.log (sizeR R)) (hy : Y ≤ sizeR R) (z : ℝ) :
    (∑ m ∈ balancedRows R Y z, (m:ℝ)⁻¹) * (Real.log (sizeR R)/128) ≤
    (1+Real.log (sizeR R)) * (Dcap R * (100 * divWidth R)) := by
  classical
  let S := balancedRows R Y z
  have he (m : ℕ) (hm : m ∈ S) : ∃ d : ℕ, d ∣ m ∧
      Real.log (sizeR R)/128 ≤ Real.log d ∧ |Real.log d - z| ≤ 20 * divWidth R :=
    (mem_filter.mp hm).2.2.2
  choose! D hD using he
  let A := S.sigma fun m => (D m).primeFactors
  let g := fun x : Σ _ : ℕ, ℕ => (x.1:ℝ)⁻¹ * logShare x.2
  have hsub : A.image route ⊆ (fewDivs R).sigma (stripUnion R z) := by
    intro a ha
    obtain ⟨⟨m,r⟩,hm,rfl⟩ := mem_image.mp ha
    obtain ⟨hm,hr⟩ := mem_sigma.mp hm
    exact route_in hy hm (hD _ hm).1 (hD _ hm).2.2 hr
  have hd (x : Σ _ : ℕ, ℕ) (h : x ∈ A) : x.2 ∣ x.1 := by
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    exact (Nat.dvd_of_mem_primeFactors hb).trans (hD _ ha).1
  have hi : Set.InjOn route (A : Set (Σ _ : ℕ, ℕ)) := by
    intro a ha b hb h
    have hi' (x : Σ _ : ℕ, ℕ) (hx : x ∈ A) :
        (fun y : Σ _ : ℕ, ℕ => (⟨y.1*y.2,y.2⟩ : Σ _ : ℕ, ℕ)) (route x) = x := by
      simp only [route,Nat.div_mul_cancel (hd x hx)]
    exact (hi' a ha).symm.trans (by rw [h,hi' b hb])
  have ht : (∑ x ∈ A.image route, g x) ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => mul_nonneg (by positivity) (logShare_nn _))).trans (strip_total hr hu hx z)
  rw [sum_image hi] at ht
  refine le_trans ?_ ht
  unfold A
  rw [sum_sigma,sum_mul]
  apply sum_le_sum
  intro m hm
  have hs := (mem_filter.mp hm).2.1.squarefree_of_dvd (hD m hm).1
  refine (mul_le_mul_of_nonneg_left (hD m hm).2.1 (by positivity : 0 ≤ (m:ℝ)⁻¹)).trans ?_
  have hlog : (∑ r ∈ (D m).primeFactors, Real.log r) = Real.log (D m) := by
    rw [← Real.log_prod (fun q hq => by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hq).ne_zero),← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hs]
  rw [← hlog,mul_sum]
  exact sum_le_sum fun r hr => strip_weight (Nat.prime_of_mem_primeFactors hr)
    ((Nat.dvd_of_mem_primeFactors hr).trans (hD m hm).1)
#print axioms balanced_mass_aux
end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma cap_saving : ∀ᶠ R : ℕ in atTop,
    25600 * divWidth R * Dcap R ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  filter_upwards [eventually_ge_atTop 1,log_error (c:=1/10) (by norm_num)
    (Real.log 25600+4)] with R hr he
  have hx := lt_of_lt_of_le (by positivity) (log_size_low R)
  have hl := le_logScale R
  unfold Dcap divWidth
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_exp,Real.log_exp,Real.log_exp]
  push_cast
  unfold logScale at *
  linarith only [he,hl,Real.log_nonneg (show (1:ℝ) ≤ 25600 by norm_num),log_nat_nonneg R]

lemma balanced_light (z : ℕ → ℕ → ℝ) :
    Light fun R Y => anyCover Y (levelR R) (balancedRows R Y (z R Y)) := by
  classical
  apply cover_light (A:=fun R Y => balancedRows R Y (z R Y))
    (fun _ _ => filter_subset _ _) saving_ten
  filter_upwards [eventually_ge_atTop 1,loglog_upper,
    log_size_top.eventually (eventually_ge_atTop 1),cap_saving] with R hr hu hx hs Y hy
  refine le_trans ?_ hs
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log (sizeR R)/128)
  refine (balanced_mass_aux hr hu hx hy _).trans ?_
  have hw0 : 0 < divWidth R := Real.exp_pos _
  have hd : 0 < Dcap R := Real.exp_pos _
  have hh := mul_le_mul_of_nonneg_right
    (show 1+Real.log (sizeR R) ≤ 2*Real.log (sizeR R) by linarith)
    (show 0 ≤ Dcap R * (100 * divWidth R) by positivity)
  exact hh.trans_eq (by ring)

noncomputable def tinyOutputs (R Y : ℕ) := range ⌊(Y:ℝ) / Real.exp (20*R)⌋₊

lemma tinyOutputs_light : Light tinyOutputs := by
  intro C hc
  filter_upwards [light_factor hc] with R hf Y _ _
  rw [tinyOutputs,card_range]
  have hi := Nat.floor_le (show 0 ≤ (Y:ℝ) / Real.exp (20*R) by positivity)
  rw [le_div_iff₀ (by positivity),mul_comm] at hi
  have hl : (10:ℝ)*R ≤ 20*R := by linarith [Nat.cast_nonneg (α:=ℝ) R]
  exact (mul_le_mul_of_nonneg_right (hf.trans (Real.exp_le_exp.mpr hl)) (Nat.cast_nonneg _)).trans hi
#print axioms balanced_light
#print axioms tinyOutputs_light
end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma band_size {R Y k p d : ℕ} {c : ℝ} (hc : 1/3 ≤ c) (hc' : c ≤ 2/3)
    (hr : 2 ≤ R) (hs : scale p = R)
    (hx : 10000*divWidth R ≤ Real.log (sizeR R)) (hp : p < k)
    (ht : p ∉ tinyOutputs R Y) (hy : k ≤ Y) (hY : 2*p ≤ Y)
    (hd : |Real.log d - c*Real.log k| ≤ divWidth R) :
    Real.log (sizeR R)/128 ≤ Real.log d ∧
      |Real.log d - c*Real.log Y| ≤ 20 * divWidth R := by
  have hk : 0 < k := by omega
  have hy0 : 0 < Y := by omega
  have hr' : (2:ℝ) ≤ R := by exact_mod_cast hr
  have h₁ : Real.log Y ≤ Real.log k + 20*R := by
    have hf : (Y:ℝ) / Real.exp (20*R) ≤ k := by
      apply le_of_lt
      apply (Nat.lt_floor_add_one _).trans_le
      rw [tinyOutputs,mem_range,not_lt] at ht
      exact_mod_cast (show ⌊(Y:ℝ) / Real.exp (20*R)⌋₊ + 1 ≤ k by omega)
    rw [div_le_iff₀ (by positivity)] at hf
    have hl := Real.log_le_log (by positivity) hf
    rwa [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hl
  have h₂ := Real.log_le_log (by positivity : (0:ℝ) < k) (Nat.cast_le.mpr hy)
  have hr0 : 1 ≤ R := by omega
  have h₃ : Real.log (sizeR R) ≤ 32*Real.log Y := by
    have h0 : 0 < sizeR (R-1) := by have := block_lower hr0; have := level_ge R; omega
    exact (adjacent_log hr0).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr ((scale_lt hs hr0).le.trans hY)))
      (by norm_num))
  have h₄ := mul_le_mul_of_nonneg_right hc (log_nat_nonneg Y)
  have h₅ := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr h₂)
  have h₆ := mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr h₂)
  have h₇ := width_ge R
  rw [abs_le] at hd
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [hd.1,hd.2,h₁,h₃,h₄,h₅,h₆,h₇,hx,Nat.cast_nonneg (α:=ℝ) R]

lemma cap_omega {R p k : ℕ} (hp : 2 < p) (hs : scale p = R)
    (hw : |(k.primeFactors.card:ℝ) - Real.log (Real.log p)| ≤ 1/10 * Real.log (Real.log p)) :
    (2:ℝ)^k.primeFactors.card ≤ Dcap R := by
  have h0 := scale_le p
  rw [hs] at h0
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hl : Real.log (Real.log p) ≤ logScale R :=
    Real.log_le_log hlog (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (show p ≤ sizeR R by omega)))
  rw [Dcap,← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  linarith only [(abs_le.mp hw).2,hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) k.primeFactors.card),le_logScale R,Nat.cast_nonneg (α:=ℝ) R]
#print axioms band_size
#print axioms cap_omega
end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma split_band {m q k d R : ℕ} {c : ℝ} (hk : 0 < k) (hq : q.Prime)
    (he : k = m*q) (hd : d ∣ k)
    (hb : |Real.log d - c*Real.log k| ≤ divWidth R) :
    (d ∣ m) ∨ (k/d ∣ m ∧ |Real.log (k/d:ℕ) - (1-c)*Real.log k| ≤ divWidth R) := by
  have hv := Nat.mul_div_cancel' hd
  have hqk : q ∣ d * (k/d) := by rw [hv,he]; exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp hqk with h|h
  · right
    constructor
    · apply Nat.dvd_of_mul_dvd_mul_right hq.pos
      rw [← he]
      exact (Nat.mul_dvd_mul_left (k/d) h).trans (dvd_of_eq (Nat.div_mul_cancel hd))
    have hd0 := Nat.pos_of_dvd_of_pos hd hk
    have h0 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hk
    have hl : Real.log d + Real.log (k/d:ℕ) = Real.log k := by
      rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul,hv]
    rw [show Real.log (k/d:ℕ) - (1-c)*Real.log k = -(Real.log d - c*Real.log k)
      by linarith,abs_neg]
    exact hb
  · left
    apply Nat.dvd_of_mul_dvd_mul_right hq.pos
    rw [← he,← hv]
    exact Nat.mul_dvd_mul_left _ h

lemma no_union_cover {a b : Finset ℕ} {X V p : ℕ}
    (h : p ∉ anyCover X V a ∧ p ∉ anyCover X V b) :
    p ∉ anyCover X V (a ∪ b) := by
  intro hh
  obtain ⟨m,hm,hh⟩ := mem_biUnion.mp hh
  rcases mem_union.mp hm with h'|h'
  · exact h.1 (mem_biUnion.mpr ⟨m,h',hh⟩)
  · exact h.2 (mem_biUnion.mpr ⟨m,h',hh⟩)
#print axioms split_band
end OMA.A277312
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


theorem separated_regular {c : ℝ} (hc : 1/3 ≤ c) (hc' : c ≤ 2/3) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∀ d : ℕ, d ∣ k → divWidth R < |Real.log d - c * Real.log k| := by
  classical
  obtain ⟨s,hs,ha⟩ := omega_normal (ε:=1/10) (by norm_num)
  have hl := (balanced_light (fun _ Y => c * Real.log Y)).union
    (balanced_light (fun _ Y => (1-c) * Real.log Y))
  refine ⟨_,hs.union ((smooth_light.image (fun k => k - carmichael k)).union
    (tinyOutputs_light.union hl)),?_⟩
  filter_upwards [ha,eventually_ge_atTop 2,width_upper]
    with R hw hr hx p hp hsc Y hY hy hout k hk hkp d hd
  simp only [mem_union,not_or] at hout
  have hv := level_ge R
  have hvp := scale_prime hsc (show 1 ≤ R by omega)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp (by omega) hk hkp
  have hlt := two_lam_lt (by omega) ho hsq hn
  have hle : k ≤ Y := by omega
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! h
    exact hout.2.1 (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,hsq,
      fun q hq => Nat.mem_primesLE.mpr ⟨h q hq,Nat.prime_of_mem_primeFactors hq⟩⟩,hkp⟩)
  have hc0 := cap_omega (by omega : 2 < p) hsc (hw p hp hsc Y hY hy hout.1 k hk hkp)
  by_contra! hb
  refine no_union_cover hout.2.2.2 (anyCover_mem_prime hv hp hvp hpk hle hsq hkp hn hq ?_)
  intro m hm hs' hm' hmul q hpq he
  have hi : m ∈ Icc 3 (Y / levelR R ^ 1000) := mem_Icc.mpr ⟨hm,
    (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < levelR R) _)).mpr hmul⟩
  have hcap : (2:ℝ)^m.primeFactors.card ≤ Dcap R :=
    (pow_le_pow_right₀ (by norm_num) (card_le_card
      (Nat.primeFactors_mono hm' hsq.ne_zero))).trans hc0
  rcases split_band (by omega : 0 < k) hpq he hd hb with hh|⟨hh,hh'⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,hs',hcap,d,hh,
      band_size hc hc' hr hsc hx hpk hout.2.2.1 hle hY hb⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hi,hs',hcap,k/d,hh,
      band_size (by linarith) (by linarith) hr hsc hx hpk hout.2.2.1 hle hY hh'⟩)
#print axioms separated_regular
end OMA.A277312
