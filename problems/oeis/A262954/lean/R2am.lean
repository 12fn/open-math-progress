import R2al
open OMA.S_oeis_a262954
namespace A262954

namespace Short
open Finset Sift Local DivSum
noncomputable section

def positivePart (n d : ℕ) := |single 1 n d|

theorem pos_eq (n d : ℕ) :
    positivePart n d = ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ) / d := by
  have hc : |(chi 1 d:ℚ)| = 1 := by unfold chi; split <;> norm_num
  unfold positivePart single
  by_cases ho : d%2=1
  · rw [if_pos ho,if_pos ho,abs_div,abs_mul,hc,one_mul,abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
  · simp [ho]

theorem pos_bound {p u t : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (n : ℕ) (ht : t < 4) :
    positivePart n (p^(4*u+t+1)) ≤ 4/(p:ℚ)^(u+1) := by
  have ho := Nat.odd_iff.mp ((Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h₂)).pow
    (n:=4*u+t+1))
  have h₁ := root_bound (k := 4*u+t+1) hp h₂ n u (by omega)
  rw [Nat.add_sub_add_right] at h₁
  have hp' : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  rw [pos_eq,if_pos ho,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : ((blocked n (p^(4*u+t+1))).card:ℚ) ≤ 4*(p:ℚ)^(4*u+t-u) := by exact_mod_cast h₁
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [mul_assoc,← pow_add,show 4*u+t-u+(u+1) = 4*u+t+1 by omega]


theorem pos_series {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (n T : ℕ) :
    (∑ k ∈ range T, positivePart n (p^(k+1))) ≤ 16/((p:ℚ)-1) := by
  let f (k : ℕ) := positivePart n (p^(k+1))
  have hp' : 1 < (p:ℚ) := by exact_mod_cast hp.one_lt
  have hp₁ : 0 < (p:ℚ)-1 := by linarith
  have ht (u : ℕ) : (∑ k ∈ range (4*u), f k) + 16/((p:ℚ)^u*(p-1)) ≤ 16/(p-1) := by
    induction u with
    | zero => simp
    | succ u ih =>
      have he : ∑ t ∈ range 4, f (4*u+t) ≤ ∑ _t ∈ range 4, 4/(p:ℚ)^(u+1) :=
        sum_le_sum fun _ ht => pos_bound hp h₂ n (mem_range.mp ht)
      rw [mul_add,mul_one,sum_range_add,add_assoc]
      apply le_trans _ ih
      apply add_le_add le_rfl
      rw [sum_const,nsmul_eq_mul,card_range] at he
      push_cast at he
      apply le_trans (add_le_add he le_rfl)
      rw [pow_succ]
      field_simp
      exact le_of_eq (by ring)
  have hs : ∑ k ∈ range T, f k ≤ ∑ k ∈ range (4*T), f k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => abs_nonneg _)
  exact hs.trans ((le_add_of_nonneg_right (by positivity)).trans (ht T))

theorem pos_local {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    partialSum (positivePart n) p k ≤ (1+20/(p:ℚ))^2 := by
  rw [partialSum,sum_range_succ']
  have he : positivePart n (p^0) = 1 := by simp [positivePart]
  rw [he]
  by_cases h₂ : p = 2
  · subst p
    have h (i : ℕ) : positivePart n (2^(i+1)) = 0 := by
      have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
      simp [pos_eq,he]
    norm_num [h]
  apply le_trans (add_le_add (pos_series hp h₂ n k) le_rfl)
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hl : 16/((p:ℚ)-1) ≤ 40/p := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  rw [show 40/(p:ℚ) = 2*(20/p) by ring] at hl
  nlinarith [sq_nonneg (20/(p:ℚ))]


theorem pos_cost {B : ℕ} {S : Finset ℕ} (hb : 1 < B)
    (hs : ∀ p ∈ S, p.Prime ∧ B < p ∧ p ≤ B^2) :
    ∏ p ∈ S, (1+20/(p:ℚ)) ≤ 2^120 := by
  have hn : 0 < B^2 := by positivity
  have h (p : ℕ) (hp : p ∈ S) :
      1+20/(p:ℚ) ≤ (1+1/((B^2:ℕ):ℚ))^(20*(B^2/p+1)) := by
    convert weight_single hn (hs p hp).1.pos (k:=4) (by decide) using 1; norm_num
  apply le_trans (prod_le_prod (fun _ _ => by positivity) h)
  rw [prod_pow_eq_pow_sum]
  apply le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (band_sum hb hs))
  rw [mul_comm 60,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (exp_le_four hn) 60).trans (by norm_num)

theorem pos_two (n k : ℕ) : partialSum (positivePart n) 2 k = 1 := by
  have h (i : ℕ) : positivePart n (2^(i+1)) = 0 := by
    have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
    simp [pos_eq,he]
  rw [partialSum,sum_range_succ']
  simp [h,show positivePart n 1 = 1 by simp [positivePart]]


theorem pos_prod (j n : ℕ) (K : ℕ → ℕ) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ cutoff j) :
    (∏ p ∈ S, partialSum (positivePart n) p (K p)) ≤ 2^(240*j) := by
  have hn (p : ℕ) : 0 ≤ partialSum (positivePart n) p (K p) :=
    sum_nonneg fun _ _ => abs_nonneg _
  induction j generalizing S with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    apply le_of_eq
    apply prod_eq_one
    intro p hp
    have h := (hs p hp).1.two_le
    have h' := (hs p hp).2
    norm_num [cutoff] at h'
    rw [show p=2 by omega,pos_two]
  | succ j ih =>
    let T := {p ∈ S | p ≤ cutoff j}
    have ht : T ⊆ S := filter_subset ..
    have hv (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≤ cutoff j :=
      ⟨(hs p (ht hp)).1,(mem_filter.mp hp).2⟩
    have hu (p : ℕ) (hp : p ∈ S \ T) : p.Prime ∧ cutoff j < p ∧ p ≤ (cutoff j)^2 := by
      obtain ⟨hp,he⟩ := mem_sdiff.mp hp
      rw [← cutoff_succ]
      exact ⟨(hs p hp).1,lt_of_not_ge fun h => he (mem_filter.mpr ⟨hp,h⟩),(hs p hp).2⟩
    have hm := prod_le_prod (fun p (_ : p ∈ S \ T) => hn p)
      (fun p hp => pos_local (hu p hp).1 n (K p))
    rw [prod_pow] at hm
    rw [← prod_sdiff ht, Nat.mul_succ, add_comm (240*j), pow_add]
    apply mul_le_mul _ (ih hv) (prod_nonneg fun p _ => hn p) (by positivity)
    apply hm.trans
    apply le_trans (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity)
      (pos_cost (cutoff_le j) hu) 2)
    rw [← pow_mul]


theorem pos_sum {j n : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 (cutoff j)) :
    (∑ d ∈ T, positivePart n d) ≤ 2^(240*j) := by
  let Z := cutoff j
  let K (p : ℕ) := Nat.log p Z
  have h : T ⊆ (pack (allP Z) K).divisors :=
    fun _ hd => pack_full (mem_Icc.mp (ht hd)).1 (mem_Icc.mp (ht hd)).2
  have hf : positivePart n 1 = 1 := by simp [positivePart]
  have hm (x y : ℕ) (_ : 0 < x) (_ : 0 < y) (hc : x.Coprime y) :
      positivePart n (x*y) = positivePart n x * positivePart n y := by
    simp only [positivePart,single_mul hc,abs_mul]
  have hp (p : ℕ) (hp : p ∈ allP Z) := (mem_allP.mp hp).1
  apply le_trans (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _))
  rw [divisors_mass hf hm hp K]
  exact pos_prod j n K (fun _ hp => mem_allP.mp hp)


theorem roots_uniform {j R n : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 R)
    (hr : R ≤ cutoff j) :
    (∑ d ∈ T, ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ)) ≤ R * 2^(240*j) := by
  have hs : T ⊆ Icc 1 (cutoff j) :=
    fun _ hd => mem_Icc.mpr ⟨(mem_Icc.mp (ht hd)).1,(mem_Icc.mp (ht hd)).2.trans hr⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (pos_sum (n:=n) hs)
    (Nat.cast_nonneg (α:=ℚ) R))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hp,hq⟩ := mem_Icc.mp (ht hd)
  have hp' : 0 < (d:ℚ) := by exact_mod_cast hp
  apply le_trans _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (d:ℚ) ≤ R)
    (show 0 ≤ positivePart n d from abs_nonneg _))
  rw [pos_eq,mul_div_cancel₀ _ hp'.ne']

theorem subset_error {j R n H : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 R)
    (hr : R ≤ cutoff j) (hh : 8*(2*H)^4 + R^2 ≤ 8*n) :
    |(∑ d ∈ T, actual n H d) - H*(∑ d ∈ T, center n d)| ≤ R * 2^(240*j) := by
  rw [mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (roots_uniform (n:=n) ht hr)
  exact sum_le_sum fun _ hd => one_error <| le_trans
    (Nat.add_le_add_left (Nat.pow_le_pow_left (mem_Icc.mp (ht hd)).2 2) _) hh


def omitted (T : Finset ℕ) (n H : ℕ) : ℚ :=
  ∑ d ∈ Icc 1 (bound n) \ T, actual n H d

theorem omitted_bound {j R n H : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 R) (hr : R ≤ cutoff j) (hh : 8*(2*H)^4 + R^2 ≤ 8*n)
    (hf : ¬GoalAt n) :
    omitted T n H ≤ 1 + R * 2^(240*j) - H*(∑ d ∈ T, center n d) := by
  have hr' : R ≤ bound n := by rw [bound,Nat.le_sqrt,← sq]; omega
  have hs : T ⊆ Icc 1 (bound n) :=
    fun _ hd => mem_Icc.mpr ⟨(mem_Icc.mp (ht hd)).1,(mem_Icc.mp (ht hd)).2.trans hr'⟩
  have he : ∀ x ∈ screen n H 0, eligible n x :=
    fun _ h => (screen_spec (by omega : (2*H)^4 ≤ n) h).1
  have hi : score n (screen n H 0) ≤ 1 := by
    by_contra! hv
    exact hf (via_sharp he (by omega))
  have hv : omitted T n H + ∑ d ∈ T, actual n H d ≤ 1 := by
    rw [omitted,sum_sdiff hs]
    have h : (score n (screen n H 0):ℚ) ≤ 1 := by exact_mod_cast hi
    simpa [score,actual] using h
  linarith only [hv,(abs_le.mp (subset_error ht hr hh)).1]

theorem cut_sixteen (j : ℕ) : (cutoff j)^65260 ≤ cutoff (j+16) := by
  unfold cutoff
  rw [← pow_mul,pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by decide))


theorem exp_fit {H j : ℕ} (hs : (cutoff j)^70000 ≤ H) :
    ((cutoff j:ℕ):ℚ)^65260 * 2^(240*(j+16)+120*j+3) ≤ H := by
  have h : j < 2^j := Nat.lt_two_pow_self
  have he : (cutoff j)^65260 * 2^(240*(j+16)+120*j+3) ≤ H := by
    apply le_trans _ hs
    unfold cutoff
    rw [← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he

theorem omitted_alg {S F H R : ℚ} {i k : ℕ}
    (hr : 1 ≤ R) (hh : R*2^(k+i+2) ≤ H)
    (hs : 1 ≤ 2^i*S) (hf : F ≤ 1 + R*2^k - H*S) :
    2^(i+1)*F ≤ -H := by
  have h₁ : 1 ≤ R*2^k := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (by norm_num))
  have h₂ : 0 ≤ H := le_trans (mul_nonneg (zero_le_one.trans hr) (by positivity)) hh
  rw [pow_add,pow_add] at hh
  rw [pow_succ]
  linarith only [hh, mul_le_mul_of_nonneg_left hs h₂,
    mul_le_mul_of_nonneg_left hf (show (0:ℚ) ≤ 2^i by positivity),
    mul_le_mul_of_nonneg_left h₁ (show (0:ℚ) ≤ 2^i by positivity)]


theorem negative_complement (j : ℕ) :
    ∃ T : Finset ℕ, Icc 1 (cutoff j) ⊆ T ∧ T ⊆ Icc 1 ((cutoff j)^65260) ∧
    ∀ {n H : ℕ}, (cutoff j)^70000 ≤ H →
      8*(2*H)^4 + ((cutoff j)^65260)^2 ≤ 8*n →
      ¬GoalAt n → 2^(120*j+2) * omitted T n H ≤ -(H:ℚ) := by
  obtain ⟨T,ht,hs,h⟩ := selected j
  refine ⟨T,ht,hs,?_⟩
  intro n H hH hn hf
  apply omitted_alg (i:=120*j+1) (k:=240*(j+16)) _ _ (h n)
    (omitted_bound hs (cut_sixteen j) hn hf)
  · exact_mod_cast (show 1 ≤ (cutoff j)^65260 from
      Nat.one_le_pow _ _ (cutoff_le j).le)
  · rw [show 240*(j+16)+(120*j+1)+2 = 240*(j+16)+120*j+3 by omega,Nat.cast_pow]
    exact exp_fit hH


end
end Short
end A262954
