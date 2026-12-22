import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

/-! Two autonomous queues with late arrivals. Strict lower-orthant CDFs
    are functions of natural cutoffs, including the impossible cutoff 0. -/
namespace Aloha
noncomputable section
open Filter

def geom : ℕ → ℝ
  | 0 => 0
  | k+1 => 1 - (1/2 : ℝ)*(1/3 : ℝ)^k

def pre (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => k+1+s

theorem preimage (q a s i : ℕ) :
    q - s + a < i ↔ q < pre s (i - a) := by
  cases he : i - a with
  | zero => simp [pre]; omega
  | succ k => simp [pre]; omega

def late (f : ℕ → ℝ) (i : ℕ) : ℝ := (3*f i + f (i-1))/4

def g (s : ℕ) := late (fun i => geom (pre s i))

theorem geom_fixed (i : ℕ) : (g 0 i + g 1 i)/2 = geom i := by
  match i with
  | 0 => norm_num [g, late, pre, geom]
  | 1 => norm_num [g, late, pre, geom]
  | k+2 =>
    simp [g, late, pre, geom, pow_succ]
    ring

theorem g_le (i : ℕ) : g 0 i ≤ g 1 i := by
  have h (j : ℕ) : geom (pre 0 j) ≤ geom (pre 1 j) := by
    cases j with
    | zero => simp [pre]
    | succ k =>
      simp only [pre, Nat.add_zero, geom, pow_succ]
      have ht : (0:ℝ) ≤ (1/3:ℝ)^k := pow_nonneg (by norm_num) _
      linarith
  unfold g late
  linarith [h i, h (i-1)]

abbrev Joint := ℕ → ℕ → ℝ

def prodCDF : Joint := fun i j => geom i * geom j

def given (F : Joint) (s t : ℕ) : Joint :=
  fun i j => late (fun x => late (fun y => F (pre s x) (pre t y)) j) i

def shared (F : Joint) : Joint :=
  fun i j => (given F 0 0 i j + given F 1 1 i j)/2

def indep (F : Joint) : Joint :=
  fun i j => (given F 0 0 i j + given F 0 1 i j +
              given F 1 0 i j + given F 1 1 i j)/4

theorem given_prod (s t i j : ℕ) :
    given prodCDF s t i j = g s i * g t j := by
  unfold given prodCDF g late
  ring

theorem fixed_indep : indep prodCDF = prodCDF := by
  funext i j
  simp only [indep, given_prod, prodCDF]
  rw [← geom_fixed i, ← geom_fixed j]
  ring

theorem shared_gain (i j : ℕ) :
    shared prodCDF i j = prodCDF i j +
      (g 1 i - g 0 i)*(g 1 j - g 0 j)/4 := by
  simp only [shared, given_prod, prodCDF]
  rw [← geom_fixed i, ← geom_fixed j]
  ring

theorem shared_mono {F G : Joint} (h : ∀ i j, F i j ≤ G i j) (i j : ℕ) :
    shared F i j ≤ shared G i j := by
  have aux (s : ℕ) : given F s s i j ≤ given G s s i j := by
    unfold given late
    linarith [h (pre s i) (pre s j), h (pre s i) (pre s (j-1)),
              h (pre s (i-1)) (pre s j), h (pre s (i-1)) (pre s (j-1))]
  unfold shared
  linarith [aux 0, aux 1]

-- Both chains may be started with the independent stationary one-queue laws.
def evolve (T : Joint → Joint) : ℕ → Joint
  | 0 => prodCDF
  | n+1 => T (evolve T n)

theorem ind_all (n : ℕ) : evolve indep n = prodCDF := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evolve, ih, fixed_indep]

theorem shared_all (n i j : ℕ) : prodCDF i j ≤ evolve shared n i j := by
  induction n generalizing i j with
  | zero => exact le_rfl
  | succ n ih =>
    rw [evolve]
    apply le_trans _ (shared_mono ih i j)
    rw [shared_gain]
    exact le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.mpr (g_le i)) (sub_nonneg.mpr (g_le j))) (by norm_num))

def rate (T : Joint → Joint) (n : ℕ) := (4/5 : ℝ) * evolve T n 1 1

theorem finite_gap (n : ℕ) :
    rate indep n = 1/5 ∧ 17/80 ≤ rate shared (n+1) := by
  constructor
  · norm_num [rate, ind_all, prodCDF, geom]
  · have h := shared_mono (shared_all n) 1 1
    rw [shared_gain] at h
    norm_num [prodCDF, geom, g, late, pre] at h
    unfold rate
    rw [evolve]
    linarith

theorem limiting_gap {x y : ℝ}
    (hi : Tendsto (rate indep) atTop (nhds x))
    (hs : Tendsto (rate shared) atTop (nhds y)) :
    x = 1/5 ∧ 17/80 ≤ y ∧ x < 33/160 ∧ 33/160 < y := by
  have hx : x = 1/5 := tendsto_nhds_unique hi (by
    have e : rate indep = fun _ => 1/5 := funext fun n => (finite_gap n).1
    rw [e]
    exact tendsto_const_nhds)
  have hy : 17/80 ≤ y := ge_of_tendsto hs (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ k => exact (finite_gap k).2)
  exact ⟨hx,hy,by linarith,by linarith⟩

#print axioms preimage
#print axioms limiting_gap
end
end Aloha

namespace Aloha
open Filter Set
noncomputable section

-- Candidate queue size at time t if the last reset was in slot t-1-n.
def cand (A S : ℤ → ℤ) (t : ℤ) (n : ℕ) : ℤ :=
  A (t-1-n) + ∑ k ∈ Finset.range n, (A (t-1-k) - S (t-1-k))

def backlog (A S : ℤ → ℤ) (t : ℤ) := sSup (range (cand A S t))

theorem next_cand (A S : ℤ → ℤ) (t : ℤ) (n : ℕ) :
    cand A S (t+1) (n+1) = cand A S t n + A t - S t := by
  unfold cand
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_sub_cancel_right, sub_zero]
  have e (x : ℕ) : t - ((x:ℤ)+1) = t-1-x := by omega
  simp only [e]
  omega

theorem max_cand {A S : ℤ → ℤ} {t : ℤ}
    (h : Tendsto (cand A S t) atTop atBot) :
    IsGreatest (range (cand A S t)) (backlog A S t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (eventually_le_atBot 0))
  obtain ⟨u,hu⟩ := ((finite_Iio N).image (cand A S t)).bddAbove
  have hb : BddAbove (range (cand A S t)) := by
    refine ⟨max u 0, ?_⟩
    rintro _ ⟨i,rfl⟩
    by_cases hi : i < N
    · exact le_max_of_le_left (hu ⟨i,hi,rfl⟩)
    · exact le_max_of_le_right (hN i (by omega))
  exact ⟨Int.csSup_mem (range_nonempty _) hb, fun _ hi => le_csSup hb hi⟩

theorem late_solution {A S : ℤ → ℤ} (ha : ∀ t, 0 ≤ A t)
    (h : ∀ t, Tendsto (cand A S t) atTop atBot) (t : ℤ) :
    0 ≤ backlog A S t ∧
    backlog A S (t+1) = max (backlog A S t - S t) 0 + A t := by
  have H := max_cand (h t)
  have K := max_cand (h (t+1))
  have upper (i : ℕ) : cand A S t i ≤ backlog A S t := H.2 (mem_range_self _)
  have upper' (i : ℕ) : cand A S (t+1) i ≤ backlog A S (t+1) := K.2 (mem_range_self _)
  have h0 := upper 0
  have h1 := upper' 0
  simp [cand] at h0 h1
  refine ⟨le_trans (ha _) h0, le_antisymm ?_ ?_⟩
  · obtain ⟨i,hi⟩ := K.1
    cases i with
    | zero => simp [cand] at hi; omega
    | succ i =>
      rw [next_cand] at hi
      specialize upper i
      omega
  · obtain ⟨i,hi⟩ := H.1
    specialize upper' (i+1)
    rw [next_cand,hi] at upper'
    omega

theorem escape {A S Q : ℕ → ℤ}
    (hq : ∀ t, Q (t+1) = max (Q t - S t) 0 + A t)
    (h : Tendsto (fun n => ∑ k ∈ Finset.range n, (A k - S k)) atTop atTop) :
    Tendsto Q atTop atTop := by
  have aux (n : ℕ) : Q 0 + (∑ k ∈ Finset.range n, (A k - S k)) ≤ Q n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, hq]; omega
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [h.eventually (eventually_ge_atTop (b - Q 0))] with i hi
  have := aux i
  omega

#print axioms late_solution
#print axioms escape
end
end Aloha

namespace Aloha
open Filter Set
noncomputable section

theorem shared_incr (n i j : ℕ) :
    evolve shared n i j ≤ evolve shared (n+1) i j := by
  induction n generalizing i j with
  | zero => exact shared_all 1 i j
  | succ n ih => exact shared_mono ih i j

theorem shared_bounded (n i j : ℕ) : evolve shared n i j ≤ 1 := by
  induction n generalizing i j with
  | zero =>
    have h (k : ℕ) : 0 ≤ geom k ∧ geom k ≤ 1 := by
      cases k with
      | zero => norm_num [geom]
      | succ k =>
        have hk : (0:ℝ) ≤ (1/3:ℝ)^k := pow_nonneg (by norm_num) _
        have h1 : (1/3:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [geom]
        constructor <;> linarith
    change geom i * geom j ≤ 1
    exact (mul_le_mul_of_nonneg_right (h i).2 (h j).1).trans (by simpa using (h j).2)
  | succ n ih =>
    have h := shared_mono (G := fun _ _ => 1) ih i j
    norm_num [shared,given,late] at h
    rw [evolve]
    norm_num [shared,given,late]
    exact h

theorem opportunity_limits :
    ∃ x y : ℝ, Tendsto (rate indep) atTop (nhds x) ∧
      Tendsto (rate shared) atTop (nhds y) ∧
      x = 1/5 ∧ 17/80 ≤ y ∧ x < 33/160 ∧ 33/160 < y := by
  have hi : Tendsto (rate indep) atTop (nhds (1/5)) := by
    have e : rate indep = fun _ => 1/5 := funext fun n => (finite_gap n).1
    rw [e]
    exact tendsto_const_nhds
  have hm : Monotone (rate shared) := by
    apply monotone_nat_of_le_succ
    intro n
    exact mul_le_mul_of_nonneg_left (shared_incr n 1 1) (by norm_num)
  have hb : BddAbove (range (rate shared)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n,rfl⟩
    unfold rate
    linarith [shared_bounded n 1 1]
  have hs := tendsto_atTop_ciSup hm hb
  exact ⟨_,_,hi,hs,limiting_gap hi hs⟩

theorem coalesce {A S Q R : ℕ → ℤ}
    (hs : ∀ t, 0 ≤ S t)
    (hq : ∀ t, Q (t+1) = max (Q t - S t) 0 + A t)
    (hr : ∀ t, R (t+1) = max (R t - S t) 0 + A t)
    (h : Tendsto (fun n => ∑ k ∈ Finset.range n, (A k - S k)) atTop atBot) :
    ∀ᶠ n in atTop, Q n = R n := by
  suffices hmeet : ∃ t, Q t = R t by
    obtain ⟨t,ht⟩ := hmeet
    refine eventually_atTop.2 ⟨t,?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ht
    | succ n hn ih => rw [hq, hr, ih]
  by_contra! hn
  have aux (n : ℕ) : max (Q n) (R n) =
      max (Q 0) (R 0) + (∑ k ∈ Finset.range n, (A k - S k)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, hq, hr]
      have ne := hn (n+1)
      rw [hq,hr] at ne
      omega
  obtain ⟨n,hn'⟩ := (h.eventually (eventually_le_atBot (-max (Q 0) (R 0) - 1))).exists
  have eq := aux n
  have ne := hn (n+1)
  rw [hq,hr] at ne
  specialize hs n
  omega

#print axioms opportunity_limits
#print axioms coalesce
end
end Aloha

namespace Aloha

abbrev Mask := Bool × Bool × Bool

def received (t u : Mask) : Mask :=
  (t.1 && u.1, t.2.1 && u.2.1, t.2.2 && u.2.2 && !t.1 && !t.2.1)

def subsetMask (t r : Mask) : Bool :=
  (!t.1 || r.1) && (!t.2.1 || r.2.1) && (!t.2.2 || r.2.2)

theorem dominance : ∀ a b c d e f x y z : Bool,
    let t := (a,b,c)
    let r := (d,e,f)
    let u := (x,y,z)
    subsetMask t r = true →
    subsetMask (t.1 && (received r u).1, t.2.1 && (received r u).2.1, t.2.2 && (received r u).2.2) (received t u) = true := by
  decide +kernel

def weighted (common : Bool) (v : Mask → Nat) : Nat :=
  let pair := fun a b => v (a,b,false) + 4 * v (a,b,true)
  if common then 2 * pair false false + 2 * pair true true
  else pair false false + pair false true + pair true false + pair true true

theorem coin_laws :
    (∀ law : Bool, weighted law (fun _ => 1) = 20) ∧
    (∀ a b c : Bool, ∀ law : Bool,
      let t := (a,b,c)
      weighted law (fun u => (received t u).1.toNat) = 10*a.toNat ∧
      weighted law (fun u => (received t u).2.1.toNat) = 10*b.toNat ∧
      weighted law (fun u => (received t u).2.2.toNat) = 16*(c && !a && !b).toNat) ∧
    weighted false (fun u => (u.1 && u.2.1).toNat) = 5 ∧
    weighted true (fun u => (u.1 && u.2.1).toNat) = 10 := by
  decide +kernel

#print axioms dominance
#print axioms coin_laws
end Aloha
