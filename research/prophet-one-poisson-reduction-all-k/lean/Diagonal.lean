import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ProphetPoisson
open Finset

/-! Q t l i is the success probability at time t at (i,l-i).
At i=0 this probability is zero.  With positive states i<j≤l-i,
condition on the first arrival before the earlier deadline, as in §4.
The two types have the same density so the sum of the two child values
suffices. The time type can be arbitrary. -/

variable {T : Type}

structure Race (Q : T → ℕ → ℕ → ℝ) : Prop where
  zero : ∀ t l, Q t l 0 = 0
  pos : ∀ t l i, i ≤ l → 0 ≤ Q t l i
  step : ∀ l i j, 0 < i → i < j → i+j ≤ l+1 →
    (∀ s, Q s l (i-1) + Q s l i ≤ Q s l (j-1) + Q s l j) →
    ∀ t, Q t (l+1) i ≤ Q t (l+1) j

theorem comparison {Q : T → ℕ → ℕ → ℝ} (h : Race Q)
    (l : ℕ) : ∀ i j, i ≤ j → i+j ≤ l → ∀ t, Q t l i ≤ Q t l j := by
  induction l with
  | zero =>
    intro i j hij hsum t
    have he : i = j := by omega
    rw [he]
  | succ l ih =>
    intro i j hij hsum t
    by_cases he : i = j
    · rw [he]
    by_cases hz : i = 0
    · rw [hz, h.zero]
      exact h.pos _ _ _ (by omega)
    apply h.step l i j (by omega) (by omega) hsum _ t
    intro s
    by_cases hs : i+j ≤ l
    · exact add_le_add (ih (i-1) (j-1) (by omega) (by omega) s)
        (ih i j hij hs s)
    · rw [add_comm (Q s l (j-1))]
      exact add_le_add (ih (i-1) j (by omega) (by omega) s)
        (ih i (j-1) (by omega) (by omega) s)

/-- A nonnegative weight is a positive combination of upper level sets.
We use the equivalent sign implication, with no distinctness assumption. -/
lemma layered (s : Finset ℕ) (a f : ℕ → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ a i)
    (hu : ∀ u : Finset ℕ, u ⊆ s →
      (∀ i ∈ u, ∀ j ∈ s, a i ≤ a j → j ∈ u) → 0 ≤ ∑ i ∈ u, f i) :
    0 ≤ ∑ i ∈ s, a i * f i := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image a hs
    let u := s.filter (fun i => a x < a i)
    have hlt : u ⊂ s := filter_ssubset.mpr ⟨x,hx,lt_irrefl _⟩
    have hpos : 0 ≤ ∑ i ∈ u, (a i - a x) * f i := by
      apply ih u hlt (fun i => a i - a x)
      · exact fun i hi => sub_nonneg.mpr (hmin i (hlt.1 hi))
      intro v hv hupp
      apply hu v (hv.trans hlt.1)
      intro i hi j hj haj
      have hxi := (mem_filter.mp (hv hi)).2
      exact hupp i hi j (mem_filter.mpr ⟨hj,hxi.trans_le haj⟩)
        (by linarith)
    have heq : (∑ i ∈ u, (a i - a x) * f i) =
        ∑ i ∈ s, (a i - a x) * f i := by
      apply sum_subset hlt.1
      intro i hi hni
      have hh : a i ≤ a x := le_of_not_gt fun h => hni (mem_filter.mpr ⟨hi,h⟩)
      rw [le_antisymm hh (hmin i hi), sub_self, zero_mul]
    rw [heq] at hpos
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at hpos
    exact le_trans (mul_nonneg (hn x hx) (hu s (by exact fun _ h => h)
      (fun _ _ _ hj _ => hj))) (sub_nonneg.mp hpos)


-- A global form of log-concavity that handles zeros as well.
def Balanced (c : ℕ → ℝ) : Prop :=
  ∀ a b i j, a+b = i+j → a ≤ i → a ≤ j → c a * c b ≤ c i * c j

lemma segment (v : Finset ℕ) (lo hi : ℕ) (hl : lo ≤ hi)
    (hv : ∀ j, j ∈ v ↔ lo ≤ j ∧ j ≤ hi) (q : ℕ → ℝ) :
    ∑ j ∈ v, (q (j+1) - q j) = q (hi+1) - q lo := by
  have he : v = range (hi+1) \ range lo := by
    ext j
    rw [hv, mem_sdiff, mem_range, mem_range]
    omega
  have hsub : range lo ⊆ range (hi+1) := by
    intro j hj
    rw [mem_range] at *
    omega
  rw [he]
  have ht := sum_sdiff (f := fun j => q (j+1) - q j) hsub
  rw [sum_range_sub, sum_range_sub] at ht
  linarith

/-- Formula (10), indexed by j=i-1. The level sets for the survival
probability are prefixes. Intersecting with an upper level set for
the product of masses gives an interval ending at most at reflection. -/
theorem diagonal (l : ℕ) (c s q : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hb : Balanced c)
    (hs : ∀ i, 0 ≤ s i) (hm : ∀ i j, i ≤ j → s j ≤ s i)
    (h0 : q 0 = 0) (hp : ∀ i, i ≤ l+1 → 0 ≤ q i)
    (hq : ∀ i j, i ≤ j → i+j ≤ l → q i ≤ q j) :
    0 ≤ ∑ x ∈ range (l+1), s (x+1) *
        ((c (x+1) * c (l-x)) * (q (x+1) - q x)) := by
  apply layered _ (fun x => s (x+1)) _ (fun _ _ => hs _)
  intro u hu hupp
  apply layered _ (fun x => c (x+1) * c (l-x)) _
    (fun _ _ => mul_nonneg (hc _) (hc _))
  intro v hv hvpp
  rcases v.eq_empty_or_nonempty with he | he
  · simp [he]
  let b := v.min' he
  let h := v.max' he
  have bv : b ∈ v := min'_mem v he
  have hv' : h ∈ v := max'_mem v he
  have bh : b ≤ h := min'_le _ _ hv'
  have hl : h ≤ l := Nat.lt_succ_iff.mp (mem_range.mp (hu (hv hv')))
  have memu : ∀ j, j ≤ h → j ∈ u := by
    intro j hj
    exact hupp h (hv hv') j (mem_range.mpr (by omega)) (hm _ _ (by omega))
  have allv : ∀ j, j ∈ v ↔ b ≤ j ∧ j ≤ h := by
    intro j
    refine ⟨fun hj => ⟨min'_le _ _ hj, le_max' _ _ hj⟩, ?_⟩
    rintro ⟨bj,jh⟩
    by_cases ht : b+1 ≤ l-j
    · exact hvpp b bv j (memu j jh)
        (hb (b+1) (l-b) (j+1) (l-j) (by omega) (by omega) ht)
    · apply hvpp h hv' j (memu j jh)
      rw [mul_comm (c (h+1))]
      exact hb (l-h) (h+1) (j+1) (l-j) (by omega) (by omega) (by omega)
  rw [segment v b h bh allv q]
  apply sub_nonneg.mpr
  by_cases hz : b = 0
  · rw [hz,h0]
    exact hp _ (by omega)
  apply hq b (h+1) (by omega)
  by_contra hn
  have hprev : b-1 ∈ v := by
    apply hvpp h hv' (b-1) (memu _ (by omega))
    rw [mul_comm (c (h+1))]
    exact hb (l-h) (h+1) (b-1+1) (l-(b-1)) (by omega) (by omega) (by omega)
  have := (allv _).mp hprev
  omega

-- Prefix computation, from residual state K=k-1. Entries with
-- negative residual need not be stored since counts only increase.
noncomputable def push (p : ℝ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1-p)*c i + p*c (i+1)

lemma push_balanced (c : ℕ → ℝ) (hb : Balanced c)
    (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Balanced (push p c) := by
  intro a b i j he hai haj
  by_cases hi : a = i
  · rw [hi, show b = j by omega]
  by_cases hj : a = j
  · rw [hj, show b = i by omega, mul_comm]
  have hp := sub_nonneg.mpr h1
  have h00 := mul_le_mul_of_nonneg_left (hb a b i j he hai haj) (mul_nonneg hp hp)
  have h10 := mul_le_mul_of_nonneg_left
    (hb (a+1) b (i+1) j (by omega) (by omega) (by omega)) (mul_nonneg h0 hp)
  have h01 := mul_le_mul_of_nonneg_left
    (hb a (b+1) i (j+1) (by omega) (by omega) (by omega)) (mul_nonneg hp h0)
  have h11 := mul_le_mul_of_nonneg_left
    (hb (a+1) (b+1) (i+1) (j+1) (by omega) (by omega) (by omega)) (mul_nonneg h0 h0)
  unfold push
  linarith only [h00,h10,h01,h11]

inductive Prefix (K : ℕ) : (ℕ → ℝ) → (ℕ → ℝ) → Prop where
  | start : Prefix K (fun i => if i = K then 1 else 0)
      (fun i => if i = K then 1 else 0)
  | trial {c w} : Prefix K c w → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      Prefix K (push p c) (push p w)
  | test {c w} : Prefix K c w → ∀ b : ℕ,
      Prefix K c (fun i => if i < b then w i else 0)

structure Valid (K : ℕ) (c w : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ c i
  bal : Balanced c
  supp : ∀ i, K < i → c i = 0
  live : ∃ s : ℕ → ℝ, (∀ i, 0 ≤ s i) ∧ Antitone s ∧ ∀ i, w i = s i * c i

theorem prefix_valid {K : ℕ} {c w : ℕ → ℝ} (h : Prefix K c w) : Valid K c w := by
  induction h with
  | start =>
    constructor
    · intro i
      split <;> simp
    · intro a b i j he hai haj
      by_cases h : a = K ∧ b = K
      · simp [h.1, h.2, show i = K by omega, show j = K by omega]
      dsimp only
      split_ifs <;> first | omega | simp_all
    · intro i hi
      simp [show i ≠ K by omega]
    · exact ⟨fun _ => 1, fun _ => zero_le_one, fun _ _ _ => le_rfl, fun i => (one_mul _).symm⟩
  | @test c w _ b ih =>
    obtain ⟨s,hs,hm,hw⟩ := ih.live
    refine ⟨ih.pos,ih.bal,ih.supp,fun i => if i < b then s i else 0,?_,?_,?_⟩
    · intro i
      dsimp only
      split <;> simp [hs]
    · intro i j hij
      dsimp only
      split_ifs <;> first | exact hm hij | exact hs _ | exact le_rfl | omega
    · intro i
      dsimp only
      split <;> simp [hw]
  | @trial c w _ p hp hp' ih =>
    have hq := sub_nonneg.mpr hp'
    have hn (i) : 0 ≤ push p c i :=
      add_nonneg (mul_nonneg hq (ih.pos i)) (mul_nonneg hp (ih.pos _))
    refine ⟨hn,push_balanced c ih.bal p hp hp',?_,?_⟩
    · intro i hi
      simp [push,ih.supp i hi,ih.supp (i+1) (by omega)]
    obtain ⟨s,hs,hm,hw⟩ := ih.live
    have hb (i : ℕ) :
        s (i+1)*push p c i ≤ push p w i ∧ push p w i ≤ s i*push p c i := by
      have hl := mul_le_mul_of_nonneg_right (hm (Nat.le_succ i)) (mul_nonneg hq (ih.pos i))
      have hu := mul_le_mul_of_nonneg_right (hm (Nat.le_succ i)) (mul_nonneg hp (ih.pos (i+1)))
      simp only [push,hw]
      constructor <;> linarith only [hl,hu]
    let r := fun i => if push p c i = 0 then s i else push p w i / push p c i
    have hr (i) : s (i+1) ≤ r i ∧ r i ≤ s i ∧ push p w i = r i*push p c i := by
      dsimp [r]
      split
      next he =>
        have hh := hb i
        rw [he, mul_zero,mul_zero] at hh
        exact ⟨hm (Nat.le_succ i),le_rfl,by rw [he,mul_zero]; exact le_antisymm hh.2 hh.1⟩
      next he =>
        have ht := lt_of_le_of_ne (hn i) (Ne.symm he)
        exact ⟨(le_div_iff₀ ht).mpr (hb i).1, (div_le_iff₀ ht).mpr (hb i).2,
          (div_mul_cancel₀ _ he).symm⟩
    refine ⟨r,fun i => le_trans (hs _) (hr i).1,?_,fun i => (hr i).2.2⟩
    intro i j hij
    rcases hij.eq_or_lt with he|hlt
    · rw [he]
    exact (hr j).2.1.trans ((hm hlt).trans (hr i).1)


-- Reindex a finitely supported array along x+r=l.
lemma regroup (K : ℕ) (f : ℕ → ℕ → ℝ)
    (hz : ∀ x r, K < x ∨ K < r → f x r = 0) :
    (∑ x ∈ range (K+1), ∑ r ∈ range (K+1), f x r) =
      ∑ l ∈ range (2*K+1), ∑ x ∈ range (l+1), f x (l-x) := by
  let N := 2*K+1
  let g := fun l x => if x ≤ l then f x (l-x) else 0
  have hr : (∑ l ∈ range N, ∑ x ∈ range (l+1), f x (l-x)) =
      ∑ l ∈ range N, ∑ x ∈ range N, g l x := by
    apply sum_congr rfl
    intro l hl
    have hl' := mem_range.mp hl
    have hsub : range (l+1) ⊆ range N := by
      intro i hi
      rw [mem_range] at *
      omega
    rw [← sum_subset (f := g l) hsub (by
      intro i _ hi
      simp only [mem_range] at hi
      exact if_neg (by omega))]
    exact sum_congr rfl fun i hi => (if_pos (Nat.lt_succ_iff.mp (mem_range.mp hi))).symm
  rw [hr, sum_comm (s := range N) (t := range N)]
  have hsub : range (K+1) ⊆ range N := by
    intro i hi
    dsimp [N]
    rw [mem_range] at *
    omega
  rw [← sum_subset (f := fun x => ∑ l ∈ range N, g l x) hsub (by
    intro x _ hx
    rw [mem_range] at hx
    apply sum_eq_zero
    intro l _
    dsimp [g]
    split
    · exact hz _ _ (Or.inl (by omega))
    · rfl)]
  apply sum_congr rfl
  intro x hx
  have hk := mem_range.mp hx
  have he : N = x + (N-x) := by unfold N; omega
  conv_rhs => rw [he, sum_range_add]
  rw [sum_eq_zero (s := range x) (f := fun l => g l x) (by
    intro l hl
    exact if_neg (not_le.mpr (mem_range.mp hl))), zero_add]
  have hsub' : range (K+1) ⊆ range (N-x) := by
    intro r hr'
    simp only [mem_range,N] at hr' ⊢
    omega
  rw [sum_subset (f := f x) hsub' (by
    intro r _ hr'
    rw [mem_range] at hr'
    exact hz _ _ (Or.inr (by omega)))]
  apply sum_congr rfl
  intro r _
  simp [g]

-- The allowance of the independent process is r-1 in the first
-- expression, and r in the second.  We require Q t l (l+1) = 0.
noncomputable def E (K : ℕ) (Q : T → ℕ → ℕ → ℝ) (t : T)
    (c : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ r ∈ range (K+1), c r * Q t (x+r) (x+1)

noncomputable def A (K : ℕ) (Q : T → ℕ → ℕ → ℝ) (t : T)
    (c : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ r ∈ range (K+1), c r * Q t (x+r) x

theorem sign {K : ℕ} {c w : ℕ → ℝ} (h : Prefix K c w)
    {Q : T → ℕ → ℕ → ℝ} (hr : Race Q)
    (hend : ∀ t l, Q t l (l+1) = 0) (t : T) :
    0 ≤ ∑ x ∈ range (K+1), w (x+1) * (E K Q t c x - A K Q t c x) := by
  obtain ⟨hc,hb,hz,s,hs,hm,hw⟩ := prefix_valid h
  let f := fun x r => w (x+1) * (c r * Q t (x+r) (x+1) - c r * Q t (x+r) x)
  have hf : ∀ x r, K < x ∨ K < r → f x r = 0 := by
    intro x r hxr
    rcases hxr with hx|hr'
    · simp [f,hw,hz (x+1) (by omega)]
    · simp [f,hz r hr']
  simp only [E,A,← sum_sub_distrib,mul_sum]
  rw [regroup K f hf]
  apply sum_nonneg
  intro l _
  have hp : ∀ i, i ≤ l+1 → 0 ≤ Q t l i := by
    intro i hi
    by_cases hle : i ≤ l
    · exact hr.pos t l i hle
    · rw [show i = l+1 by omega,hend]
  have ht := diagonal l c s (Q t l) hc hb hs (fun _ _ h => hm h)
    (hr.zero _ _) hp (fun i j hij hij' => comparison hr l i j hij hij' t)
  refine le_trans ht (le_of_eq (sum_congr rfl ?_))
  intro x hx
  rw [mem_range] at hx
  dsimp [f]
  rw [hw, show x + (l-x) = l by omega]
  ring

/-- The scalar inequality (7) and the sign lemma imply nonpositivity
of the derivative.  U and G are continuation values and time
derivatives at the cut. The derivative with respect to the parameter
is A, as in (6). Here x is the path state minus one. -/
theorem derivative {K : ℕ} {c w : ℕ → ℝ} (h : Prefix K c w)
    {Q : T → ℕ → ℕ → ℝ} (hr : Race Q)
    (hend : ∀ t l, Q t l (l+1) = 0) (t : T)
    (U G : ℕ → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (ht : ∀ x ∈ range K, G (x+1) = (1-p)*A K Q t c (x+1) + p*E K Q t c x)
    (hg : ∀ x ∈ range K, G (x+1) ≤ U (x+1) - U x) :
    (∑ x ∈ range K, w (x+1) *
        (U x - U (x+1) + (1-p)*A K Q t c (x+1) + p*A K Q t c x)) ≤ 0 := by
  have hn := sign h hr hend t
  obtain ⟨hc,_,hz,s,hs,_,hw⟩ := prefix_valid h
  have hw0 : w (K+1) = 0 := by rw [hw,hz _ (by omega),mul_zero]
  rw [sum_range_succ,hw0,zero_mul,add_zero] at hn
  apply le_trans _ (neg_nonpos.mpr (mul_nonneg hp hn))
  rw [mul_sum,← sum_neg_distrib]
  apply sum_le_sum
  intro x hx
  have hi := hg x hx
  rw [ht x hx] at hi
  have hm := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ w (x+1) by rw [hw]; exact mul_nonneg (hs _) (hc _))
  linarith only [hm]

/-! Analytic input from §§2–4. Cumulative state masses c and path masses
w are as in Prefix. U c i is the continuation at time zero. We use
nonnegative times for Q. The actual reward used at a test is payoff c i. -/

abbrev Law := ℕ → ℝ
abbrev Value := Law → ℕ → ℝ

structure Continuation (K : ℕ) (payoff U : Value) : Prop where
  zero : ∀ c w, Prefix K c w → U c 0 = 0
  obstacle : ∀ c w, Prefix K c w → ∀ i, 0 < i → i ≤ K → payoff c i ≤ U c i
  cont : ∀ c w, Prefix K c w → ∀ i, i ≤ K →
    ContinuousOn (fun p => U (push p c) i) (Set.Icc 0 1)
  sensitivity : ∀ c w, Prefix K c w → ∀ p : ℝ, p ∈ Set.Ioo (0:ℝ) 1 →
    ∃ Q : Set.Ici (0:ℝ) → ℕ → ℕ → ℝ, Race Q ∧ (∀ t l, Q t l (l+1) = 0) ∧
    (∀ i, i ≤ K →
      HasDerivAt (fun r => U (push r c) i) (A K Q ⟨0,by simp⟩ c i) p) ∧
    (∀ x ∈ range K, (1-p)*A K Q ⟨0,by simp⟩ c (x+1) + p*E K Q ⟨0,by simp⟩ c x ≤
      U (push p c) (x+1) - U (push p c) x)

noncomputable def mix (K : ℕ) (c w : Law) (U : Value) (p : ℝ) : ℝ :=
  ∑ x ∈ range K, w (x+1)*((1-p)*U (push p c) (x+1) + p*U (push p c) x)

variable {K : ℕ} {c w : Law} {payoff U : Value}

theorem mix_antitone (h : Prefix K c w) (env : Continuation K payoff U) :
    AntitoneOn (mix K c w U) (Set.Icc 0 1) := by
  have hd (p) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      ∃ z, HasDerivAt (mix K c w U) z p ∧ z ≤ 0 := by
    obtain ⟨Q,hr,he,hd,hg⟩ := env.sensitivity c w h p hp
    let t : Set.Ici (0:ℝ) := ⟨0,by simp⟩
    let G := fun i => (1-p)*A K Q t c i + p*E K Q t c (i-1)
    have hh := derivative h hr he t (U (push p c)) G p hp.1.le
      (fun x _ => by simp [G]) (fun x hx => by simpa [G] using hg x hx)
    refine ⟨_,?_,hh⟩
    unfold mix
    apply HasDerivAt.fun_sum
    intro x hx
    rw [mem_range] at hx
    have hid := hasDerivAt_id' p
    have hterm := (((hid.const_sub 1).fun_mul (hd (x+1) (by omega))).fun_add
      (hid.fun_mul (hd x (by omega)))).const_mul (w (x+1))
    convert hterm using 1 <;> first | rfl | (dsimp [t]; ring)
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
  · unfold mix
    apply continuousOn_finsetSum
    intro x hx
    rw [mem_range] at hx
    apply continuousOn_const.mul
    exact ((continuousOn_const.sub continuousOn_id).mul (env.cont c w h (x+1) (by omega))).add
      (continuousOn_id.mul (env.cont c w h x (by omega)))
  · rw [interior_Icc]
    intro p hp
    obtain ⟨_,hh,_⟩ := hd p hp
    exact hh.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro p hp
    obtain ⟨_,hh,hle⟩ := hd p hp
    rw [hh.deriv]
    exact hle

noncomputable def remaining (K : ℕ) (U : Value) (c w : Law) : ℝ :=
  ∑ x ∈ range K, w (x+1)*U c (x+1)

theorem trial_cut (h : Prefix K c w) (env : Continuation K payoff U)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    remaining K U (push p c) (push p w) ≤ remaining K U c w := by
  have h0 : push 0 c = c := by funext i; simp [push]
  have hz : mix K c w U 0 = remaining K U c w := by simp [mix,h0,remaining]
  rw [← hz]
  apply le_trans _ (mix_antitone h env (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
    ⟨hp,hp'⟩ hp)
  obtain ⟨_,_,hs,s,_,_,hw⟩ := prefix_valid h
  have hlast : w (K+1) = 0 := by rw [hw,hs _ (by omega),mul_zero]
  have hfirst := env.zero _ _ (h.trial p hp hp')
  let f := fun x => w (x+1) * (p * U (push p c) x)
  have he := (sum_range_succ f K).symm.trans (sum_range_succ' f K)
  have hK : f K = 0 := by simp [f,hlast]
  have hZ : f 0 = 0 := by simp [f,hfirst]
  rw [hK,hZ,add_zero,add_zero] at he
  unfold remaining mix
  simp only [mul_add, sum_add_distrib]
  rw [he, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  dsimp [f]
  rw [push]
  exact le_of_eq (by ring)

noncomputable def stopped (K : ℕ) (payoff : Value) (c w : Law) (b : ℕ) : ℝ :=
  ∑ x ∈ range K, if x+1 < b then 0 else w (x+1)*payoff c (x+1)

theorem test_cut (h : Prefix K c w) (env : Continuation K payoff U)
    (b : ℕ) :
    stopped K payoff c w b +
      remaining K U c (fun i => if i < b then w i else 0) ≤ remaining K U c w := by
  obtain ⟨hc,_,_,s,hs,_,hw⟩ := prefix_valid h
  unfold stopped remaining
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [mem_range] at hx
  dsimp only
  split
  · simp
  · rw [zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (env.obstacle c w h _ (by omega) (by omega))
      (by rw [hw]; exact mul_nonneg (hs _) (hc _))

/-- c is the unconditional mass vector. w is the part still in play.
R is the expected reward accumulated at positive-state stops.
The stopping tests need not even be in any prescribed order. -/
inductive History (K : ℕ) (payoff : Value) : Law → Law → ℝ → Prop where
  | start : History K payoff (fun i => if i = K then 1 else 0)
      (fun i => if i = K then 1 else 0) 0
  | trial {c w R} : History K payoff c w R → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      History K payoff (push p c) (push p w) R
  | test {c w R} : History K payoff c w R → ∀ b : ℕ,
      History K payoff c (fun i => if i < b then w i else 0) (R+stopped K payoff c w b)

variable {R : ℝ}

lemma history_prefix (h : History K payoff c w R) : Prefix K c w := by
  induction h with
  | start => exact Prefix.start
  | trial _ p hp hp' ih => exact ih.trial p hp hp'
  | test _ b ih => exact ih.test b

theorem cut_bound (hK : 0 < K) (env : Continuation K payoff U)
    (h : History K payoff c w R) :
    R + remaining K U c w ≤ U (fun i => if i = K then 1 else 0) K := by
  induction h with
  | start =>
    cases K with
    | zero => omega
    | succ L =>
      rw [zero_add,remaining,sum_range_succ]
      rw [sum_eq_zero (by
        intro x hx
        rw [mem_range] at hx
        simp [show x ≠ L by omega])]
      simp
  | trial hist p hp hp' ih =>
    exact le_trans (add_le_add le_rfl (trial_cut (history_prefix hist) env p hp hp')) ih
  | test hist b ih =>
    rw [add_assoc]
    exact le_trans (add_le_add le_rfl (test_cut (history_prefix hist) env b)) ih

/-- The last block test has threshold 1, so no positive state survives. -/
theorem final_bound (hK : 0 < K) (env : Continuation K payoff U)
    (h : History K payoff c w R) (hz : ∀ i, 0 < i → w i = 0) :
    R ≤ U (fun i => if i = K then 1 else 0) K := by
  have hb := cut_bound hK env h
  have he : remaining K U c w = 0 :=
    sum_eq_zero fun x _ => by rw [hz _ (by omega),zero_mul]
  rwa [he,add_zero] at hb

#print axioms comparison
#print axioms diagonal
#print axioms prefix_valid
#print axioms sign
#print axioms derivative
#print axioms trial_cut
#print axioms final_bound
end ProphetPoisson
