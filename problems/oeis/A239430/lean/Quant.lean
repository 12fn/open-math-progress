import Joined
open OMA.S_oeis_a239430
namespace A239430.Local
open Finset Filter Real
noncomputable section

def mass (x h : ℕ) : ℝ := ↑(∑ n ∈ Ioc x (x+h), a n)

lemma mass_halves (x h : ℕ) :
    mass x h + mass (x+h) h = mass x (h+h) := by
  unfold mass
  rw [← Nat.cast_add, sum_Ioc_consecutive _ (by omega) (by omega), Nat.add_assoc]

lemma mass_rect {n z y : ℕ} (h : z + y ≤ n+n) :
    (primesTo z).card * (squaresFrom n y).card ≤ ∑ s ∈ Ioc n (n+n), a s := by
  let W (n : ℕ) := (Ico 1 n).filter fun k =>
    (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))
  change (primesTo z).card * (squaresFrom n y).card ≤ ∑ s ∈ Ioc n (n+n), (W s).card
  rw [← card_product, ← card_sigma]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (⟨p.1+p.2,p.1⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨k,m⟩ hp
    obtain ⟨hk,hm⟩ := mem_product.mp hp
    obtain ⟨hk,hpk⟩ := mem_filter.mp hk
    obtain ⟨hm,hsm⟩ := mem_filter.mp hm
    rw [mem_Ioc] at hk hm
    apply mem_sigma.mpr
    refine ⟨mem_Ioc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩,hpk,?_⟩⟩
    simpa using hsm
  · rintro ⟨k,m⟩ _ ⟨l,j⟩ _ he
    have hsum := congrArg Sigma.fst he
    have hk := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    simp only at hsum hk
    exact Prod.ext hk (by dsimp; omega)

theorem mass_lower : ∀ᶠ n : ℕ in atTop,
    0.00002 * n * √(n:ℝ) ≤ mass n n * (log n)^3 := by
  filter_upwards [K_lower,M_lower,eventually_ge_atTop 2] with n hk hm hn
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hcard : ((primesTo (n/100)).card : ℝ) * (squaresFrom n (2*n-n/100)).card ≤ mass n n := by
    unfold mass
    exact_mod_cast mass_rect (n:=n) (z:=n/100) (y:=2*n-n/100) (by omega)
  calc
    _ = (0.002*n) * (0.01*√(n:ℝ)) := by ring
    _ ≤ _ := (mul_le_mul hk hm (by positivity) (by positivity)).trans (by
      convert mul_le_mul_of_nonneg_right hcard (pow_nonneg hl 3) using 1
      ring)

lemma geom_dominates : ∀ᶠ d : ℕ in atTop,
    (11/4:ℝ)^d * d^3 < 0.00002 * 2^d * √((2:ℝ)^d) := by
  have hr : 1 < 2*√2/(11/4:ℝ) := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 3 hr).eventually
    (gt_mem_nhds (show (0:ℝ) < 0.00002 by norm_num))] with d hd
  have hs : √((2:ℝ)^d) = (√2)^d := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  change (d:ℝ)^3 / (2*√2/(11/4:ℝ))^d < 0.00002 at hd
  rw [div_pow,div_div_eq_mul_div,div_lt_iff₀ (by positivity),mul_pow] at hd
  rwa [hs,mul_comm ((11/4:ℝ)^d),mul_assoc]


theorem dyadic_mass : ∀ᶠ d : ℕ in atTop, (11/4:ℝ)^d < mass (2^d) (2^d) := by
  have ht : Tendsto (fun d : ℕ => 2^d : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually mass_lower,geom_dominates,eventually_ge_atTop 1]
    with d hm hg hd
  push_cast at hm
  rw [log_pow] at hm
  have hl : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd' : 0 < (d:ℝ) := by positivity
  have h1 : (d:ℝ) * log 2 ≤ d := mul_le_of_le_one_right hd'.le hl
  have h2 : 0 ≤ mass (2^d) (2^d) := by unfold mass; positivity
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (d:ℝ)^3)).mp
  exact hg.trans_le (hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h1 3) h2))

def skew (x h s : ℕ) : Prop :=
  (s ≤ x+h ∧ 7*mass x h < 4*mass (x+h) h) ∨
  (x+h < s ∧ 7*mass (x+h) h < 4*mass x h)

theorem skew_of_low {x d s : ℕ} (hs : s ∈ Ioc x (x+2^d))
    (h : (11/4:ℝ)^d < mass x (2^d)) (ha : a s < 2) :
    ∃ j < d, ∃ q : ℕ, let u := x+q*2^(j+1)
      s ∈ Ioc u (u+2^(j+1)) ∧ skew u (2^j) s := by
  induction d generalizing x with
  | zero =>
    rw [mem_Ioc,pow_zero] at hs
    rw [pow_zero,pow_zero,mass,(show Ioc x (x+1) = {x+1} by ext; rw [mem_Ioc,mem_singleton]; omega),sum_singleton,
       show x+1=s by omega] at h
    have h' : 1 < a s := by exact_mod_cast h
    omega
  | succ d ih =>
    by_cases hh : skew x (2^d) s
    · exact ⟨d,by omega,0,by simpa using And.intro hs hh⟩
    rw [mem_Ioc,pow_succ] at hs
    rw [pow_succ,pow_succ,mul_two,← mass_halves] at h
    unfold skew at hh
    rcases le_or_gt s (x+2^d) with hside|hside
    · have hl : 4*mass (x+2^d) (2^d) ≤ 7*mass x (2^d) :=
        le_of_not_gt (fun h => hh (.inl ⟨hside,h⟩))
      obtain ⟨j,hj,q,hq⟩ := ih (x:=x) (mem_Ioc.mpr ⟨hs.1,hside⟩) (by linarith)
      exact ⟨j,by omega,q,hq⟩
    · have hr : 4*mass x (2^d) ≤ 7*mass (x+2^d) (2^d) :=
        le_of_not_gt (fun h => hh (.inr ⟨hside,h⟩))
      obtain ⟨j,hj,q,hq⟩ := ih (x:=x+2^d) (mem_Ioc.mpr ⟨hside,by omega⟩) (by linarith)
      refine ⟨j,by omega,2^(d-(j+1))+q,?_⟩
      have he : x+(2^(d-(j+1))+q)*2^(j+1) = x+2^d+q*2^(j+1) := by
        rw [add_mul,← pow_add,Nat.sub_add_cancel (by omega),Nat.add_assoc]
      dsimp only
      rw [he]
      exact hq


theorem necessary_skew : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Ioc (2^d) (2^(d+1)),
    a s < 2 → ∃ j < d, ∃ q : ℕ, let u := 2^d+q*2^(j+1)
      s ∈ Ioc u (u+2^(j+1)) ∧ skew u (2^j) s := by
  filter_upwards [dyadic_mass] with d hd
  intro s hs ha
  rw [pow_succ,mul_two] at hs
  exact skew_of_low hs hd ha


lemma geom_strong : ∀ᶠ d : ℕ in atTop,
    (451/160:ℝ)^d * d^3 < 0.00001 * 2^d * √((2:ℝ)^d) := by
  have hr : 1 < 2*√2/(451/160:ℝ) := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 3 hr).eventually
    (gt_mem_nhds (show (0:ℝ) < 0.00001 by norm_num))] with d hd
  have hs : √((2:ℝ)^d) = (√2)^d := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  change (d:ℝ)^3 / (2*√2/(451/160:ℝ))^d < 0.00001 at hd
  rw [div_pow,div_div_eq_mul_div,div_lt_iff₀ (by positivity),mul_pow] at hd
  rwa [hs,mul_comm ((451/160:ℝ)^d),mul_assoc]


theorem dyadic_strong : ∀ᶠ d : ℕ in atTop, 2 * (451/160:ℝ)^d < mass (2^d) (2^d) := by
  have ht : Tendsto (fun d : ℕ => 2^d : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually mass_lower,geom_strong,eventually_ge_atTop 1]
    with d hm hg hd
  push_cast at hm
  rw [log_pow] at hm
  have hl : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd' : 0 < (d:ℝ) := by positivity
  have h1 : (d:ℝ) * log 2 ≤ d := mul_le_of_le_one_right hd'.le hl
  have h2 : 0 ≤ mass (2^d) (2^d) := by unfold mass; positivity
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (d:ℝ)^3)).mp
  have h3 := hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) h2)
  linarith


def jump (x h s : ℕ) (B : ℝ) : Prop :=
  (s ≤ x+h ∧ 7*mass x h + 3*B*h < 4*mass (x+h) h) ∨
  (x+h < s ∧ 7*mass (x+h) h + 3*B*h < 4*mass x h)

lemma jump_of_low {x d s : ℕ} {B : ℝ} (hs : s ∈ Ioc x (x+2^d))
    (h : 2*B*(11/4:ℝ)^d < mass x (2^d) + B*↑(2^d:ℕ)) (ha : ↑(a s) ≤ B) :
    ∃ j < d, ∃ q : ℕ, let u := x+q*2^(j+1)
      s ∈ Ioc u (u+2^(j+1)) ∧ jump u (2^j) s B := by
  induction d generalizing x with
  | zero =>
    rw [mem_Ioc,pow_zero] at hs
    rw [pow_zero,pow_zero,mass,(show Ioc x (x+1) = {x+1} by ext; rw [mem_Ioc,mem_singleton]; omega),
       sum_singleton,show x+1=s by omega] at h
    push_cast at h
    linarith
  | succ d ih =>
    by_cases hh : jump x (2^d) s B
    · exact ⟨d,by omega,0,by simpa using And.intro hs hh⟩
    rw [mem_Ioc,pow_succ] at hs
    rw [pow_succ,pow_succ,mul_two,← mass_halves,Nat.cast_add] at h
    unfold jump at hh
    rcases le_or_gt s (x+2^d) with hside|hside
    · have hl : 4*mass (x+2^d) (2^d) ≤ 7*mass x (2^d) + 3*B*↑(2^d:ℕ) :=
        le_of_not_gt (fun h => hh (.inl ⟨hside,h⟩))
      obtain ⟨j,hj,q,hq⟩ := ih (x:=x) (mem_Ioc.mpr ⟨hs.1,hside⟩) (by linarith)
      exact ⟨j,by omega,q,hq⟩
    · have hr : 4*mass x (2^d) ≤ 7*mass (x+2^d) (2^d) + 3*B*↑(2^d:ℕ) :=
        le_of_not_gt (fun h => hh (.inr ⟨hside,h⟩))
      obtain ⟨j,hj,q,hq⟩ := ih (x:=x+2^d) (mem_Ioc.mpr ⟨hside,by omega⟩) (by linarith)
      refine ⟨j,by omega,2^(d-(j+1))+q,?_⟩
      have he : x+(2^(d-(j+1))+q)*2^(j+1) = x+2^d+q*2^(j+1) := by
        rw [add_mul,← pow_add,Nat.sub_add_cancel (by omega),Nat.add_assoc]
      dsimp only
      rw [he]
      exact hq

theorem necessary_jump : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Ioc (2^d) (2^(d+1)),
    (a s : ℝ) ≤ (41/40:ℝ)^d → ∃ j < d, ∃ q : ℕ, let u := 2^d+q*2^(j+1)
      s ∈ Ioc u (u+2^(j+1)) ∧ jump u (2^j) s ((41/40:ℝ)^d) := by
  filter_upwards [dyadic_strong] with d hd
  intro s hs ha
  rw [pow_succ,mul_two] at hs
  apply jump_of_low hs _ ha
  rw [mul_assoc,← mul_pow,show (41/40:ℝ)*(11/4)=451/160 by norm_num]
  exact hd.trans_le (le_add_of_nonneg_right (by positivity))

lemma jump_scale (d : ℕ) : (2:ℝ)^d ≤ ((41/40:ℝ)^d)^30 := by
  rw [← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _


lemma adjacent_lower (n : ℕ) : joins n ≤ a n := by
  rw [a_eq,split_left,split_right,joins]
  omega

lemma adjacent_upper (n : ℕ) : joins n ≤ a (n+2) := by
  rw [a_eq,conv_left (show P 0 = 0 by decide),conv_right (show S 0 = 0 by decide),
    shift_left,shift_right,joins]
  omega

lemma forward_bound {n T : ℕ} (h : a (n+1) ≤ 1) (j : ℕ)
    (hc : ∀ i ∈ Ico n (n+j), starts i ≤ T) :
    runs (n+j) ≤ 1+j*T ∧ a (n+j+1) ≤ 1+j*(1+j*T) := by
  induction j with
  | zero =>
    have := runs_count n
    simp
    omega
  | succ j ih =>
    obtain ⟨hr,ha⟩ := ih (fun i hi => hc i (by rw [mem_Ico] at *; omega))
    have h1 := hc (n+j) (mem_Ico.mpr ⟨by omega,by omega⟩)
    have h2 := runs_step (n+j)
    have h3 := adjacent_lower (n+j+1)
    have h4 := runs_count (n+j+1)
    rw [← Nat.add_assoc n j 1]
    constructor
    · rw [Nat.succ_mul]; omega
    · nlinarith

lemma backward_bound {n T : ℕ} (h : a (n+1) ≤ 1) (j : ℕ) (hj : j ≤ n)
    (hc : ∀ i ∈ Ico (n-j) n, ends i ≤ T) :
    runs (n-j) ≤ 1+j*T ∧ a (n-j+1) ≤ 1+j*(1+j*T) := by
  induction j with
  | zero =>
    have := runs_count n
    simp
    omega
  | succ j ih =>
    obtain ⟨hr,ha⟩ := ih (by omega) (fun i hi => hc i (by rw [mem_Ico] at hi ⊢; omega))
    have h1 := hc (n-(j+1)) (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    have h2 := runs_step (n-(j+1))
    have h3 := adjacent_upper (n-(j+1))
    have h4 := runs_count (n-(j+1))
    rw [show n-j=n-(j+1)+1 by omega] at hr ha
    constructor
    · rw [Nat.succ_mul]; omega
    · nlinarith

lemma close_bound {n T t : ℕ} (ht : 0 < t) (h : a (n+1) ≤ 1) (hT : 1 ≤ T)
    (hl : n+1 ≤ t+2*T) (hr : t ≤ n+1+2*T)
    (hc : ∀ i ∈ Ico n (n+2*T), starts i ≤ T)
    (he : ∀ i ∈ Ico (n-2*T) n, ends i ≤ T) : a t ≤ 7*T^3 := by
  have bound (j : ℕ) (hj : j ≤ 2*T) : 1+j*(1+j*T) ≤ 7*T^3 := by
    apply le_trans (b := 1+2*T*(1+2*T*T))
    · gcongr
    have hx : T ≤ T^3 := Nat.le_self_pow (by decide) _
    nlinarith
  rcases le_total (n+1) t with h'|h'
  · let j := t-(n+1)
    have hj : j ≤ 2*T := by unfold j; omega
    rw [show t=n+j+1 by unfold j; omega]
    exact (forward_bound (T:=T) h j (fun i hi => hc i (by rw [mem_Ico] at hi ⊢; omega))).2.trans
      (bound j hj)
  · let j := n+1-t
    have hj : j ≤ 2*T := by unfold j; omega
    have hj' : j ≤ n := by unfold j; omega
    rw [show t=n-j+1 by unfold j; omega]
    exact (backward_bound (T:=T) h j hj' (fun i hi => he i (by rw [mem_Ico] at hi ⊢; omega))).2.trans
      (bound j hj)


lemma mass_ceiling {x h L : ℕ} (ha : ∀ t ∈ Ioc x (x+h), a t ≤ L) :
    mass x h ≤ (L:ℝ)*h := by
  unfold mass
  have h1 := sum_le_sum ha
  rw [sum_const,Nat.card_Ioc,(show x+h-x=h by omega),smul_eq_mul,mul_comm] at h1
  exact_mod_cast h1

lemma jump_far {x h n T : ℕ} {B : ℝ} (hT : 1 ≤ T) (hb : 10*(T:ℝ)^3 ≤ B)
    (hs : n+1 ∈ Ioc x (x+(h+h))) (hj : jump x h (n+1) B) (ha : a (n+1) ≤ 1)
    (hc : ∀ i ∈ Ico n (n+2*T), starts i ≤ T)
    (he : ∀ i ∈ Ico (n-2*T) n, ends i ≤ T) : T < h := by
  rw [mem_Ioc] at hs
  by_contra! hh
  have h1 : mass x h ≤ (7*(T:ℝ)^3)*h := by
    convert mass_ceiling (x:=x) (h:=h) (L:=7*T^3)
      (fun t ht => close_bound (by rw [mem_Ioc] at ht; omega) ha hT
        (by rw [mem_Ioc] at ht; omega) (by rw [mem_Ioc] at ht; omega) hc he) using 1
    push_cast
    rfl
  have h2 : mass (x+h) h ≤ (7*(T:ℝ)^3)*h := by
    convert mass_ceiling (x:=x+h) (h:=h) (L:=7*T^3)
      (fun t ht => close_bound (by rw [mem_Ioc] at ht; omega) ha hT
        (by rw [mem_Ioc] at ht; omega) (by rw [mem_Ioc] at ht; omega) hc he) using 1
    push_cast
    rfl
  have h3 : 0 ≤ mass x h := by unfold mass; positivity
  have h4 : 0 ≤ mass (x+h) h := by unfold mass; positivity
  have h5 := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg h)
  have h6 : 0 ≤ (T:ℝ)^3*h := by positivity
  rcases hj with h|h <;> linarith [h.2]

theorem scale_alternative : ∀ᶠ d : ℕ in atTop, ∀ n : ℕ,
    n+1 ∈ Ioc (2^d) (2^(d+1)) → a (n+1) < 2 →
    ∀ T : ℕ, 1 ≤ T → 10*(T:ℝ)^3 ≤ (41/40:ℝ)^d →
      (∃ i ∈ Ico n (n+2*T), T < starts i) ∨
      (∃ i ∈ Ico (n-2*T) n, T < ends i) ∨
      ∃ j < d, T < 2^j ∧ ∃ q : ℕ, let u := 2^d+q*2^(j+1)
        n+1 ∈ Ioc u (u+2^(j+1)) ∧ jump u (2^j) (n+1) ((41/40:ℝ)^d) := by
  filter_upwards [necessary_jump] with d hd
  intro n hs ha T hT hb
  by_cases h1 : ∃ i ∈ Ico n (n+2*T), T < starts i
  · exact .inl h1
  by_cases h2 : ∃ i ∈ Ico (n-2*T) n, T < ends i
  · exact .inr (.inl h2)
  push Not at h1 h2
  have h3 : (a (n+1):ℝ) ≤ 1 := by exact_mod_cast (show a (n+1) ≤ 1 by omega)
  obtain ⟨j,hj,q,hx,hjump⟩ := hd (n+1) hs (h3.trans (one_le_pow₀ (by norm_num)))
  refine .inr (.inr ⟨j,hj,?_,q,hx,hjump⟩)
  apply jump_far hT hb _ hjump (by omega) h1 h2
  rw [← mul_two,← pow_succ]
  exact hx


end
end A239430.Local
