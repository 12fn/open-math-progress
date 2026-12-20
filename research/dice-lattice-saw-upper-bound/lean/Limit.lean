import Bound
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Dice
open Filter Topology Real

/-- Keep going in a straight line. -/
theorem straight (k : Nat) (x : Pt) (H : Finset Pt) (U : Finset Face)
    (h : ∀ a ∈ H, a.1 ≤ x.1) (u : ∀ s ∈ U, ∀ a ∈ s, a.1 ≤ x.1) :
    0 < count k x H U := by
  induction k generalizing x H U with
  | zero => simp [count]
  | succ k ih =>
    let d : Turn := (x + (1,0), x + (0,1))
    have hd : d ∈ fan x := List.mem_map.mpr ⟨((1,0),(0,1)),List.mem_cons_self,rfl⟩
    have he : x.1 < d.1.1 := by simp [d]
    have ht : d.1 ∈ triangle x d := by simp [triangle]
    have ok : ¬ (d.1 ∈ H ∨ triangle x d ∈ U) :=
      fun e => e.elim (fun ha => he.not_ge (h _ ha)) (fun ha => he.not_ge (u _ ha _ ht))
    rw [count]
    apply lt_of_lt_of_le _ (List.le_sum_of_mem (List.mem_map_of_mem (f := term (count k) x H U) hd))
    rw [term, if_neg ok]
    apply ih
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact he.le
      · exact (h _ ha).trans he.le
    · intro s hs a ha
      rcases Finset.mem_insert.mp hs with rfl|hs
      · simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl|rfl|rfl <;> simp [d]
      · exact (u _ hs _ ha).trans he.le

theorem epos (k : Nat) : 0 < evenCount k :=
  straight k _ _ _ (by simp) (by simp)

theorem translate_le (k : Nat) (z x : Pt)
    (H H' : Finset Pt) (U U' : Finset Face)
    (h : ∀ a ∈ H, z + a ∈ H') (u : ∀ s ∈ U, s.image (z + ·) ∈ U') :
    count k (z + x) H' U' ≤ count k x H U := by
  induction k generalizing x H H' U U' with
  | zero => simp [count]
  | succ k ih =>
    rw [count,count, ((shift_chart z x).map _).sum_eq, List.map_map]
    apply List.sum_le_sum
    intro d _
    have e : (triangle x d).image (z + ·) = triangle (z+x) (both (z+·) d) := by
      simp [triangle, both]
    simp only [Function.comp_apply,term]
    split
    · exact Nat.zero_le _
    next hn =>
      rw [if_neg (show ¬(d.1 ∈ H ∨ triangle x d ∈ U) from fun a =>
        a.elim (fun b => hn (.inl (h _ b))) (fun b => hn (.inr (e ▸ u _ b))))]
      apply ih
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl|ha
        · simp
        · exact Finset.mem_insert_of_mem (h _ ha)
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl|hs
        · rw [e]; simp
        · exact Finset.mem_insert_of_mem (u _ hs)

theorem concat_le (k m : Nat) (x : Pt) (H : Finset Pt) (U : Finset Face) :
    count (k+m) x H U ≤ count k x H U * evenCount m := by
  induction k generalizing x H U with
  | zero =>
    simpa [evenCount,count] using translate_le m x 0 ∅ H ∅ U (by simp) (by simp)
  | succ k ih =>
    rw [Nat.succ_add, count, count]
    refine le_trans (le_of_eq (mul_one _).symm) (bounded_sum (fan x) _ _ _ _ ?_)
    intro d _
    simp only [term,mul_one]
    split
    · simp
    · exact ih _ _ _

noncomputable def entropy (k : Nat) := log (evenCount k : ℝ)

theorem ep (k : Nat) : 0 < (evenCount k : ℝ) := by exact_mod_cast epos k

theorem sub : Subadditive entropy := by
  intro k m
  unfold entropy
  rw [← log_mul (ep k).ne' (ep m).ne']
  apply log_le_log (ep _)
  exact_mod_cast concat_le k m 0 ∅ ∅

theorem lower : BddBelow (Set.range fun k => entropy k / (k : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  apply div_nonneg _ (by positivity)
  apply log_nonneg
  exact_mod_cast Nat.succ_le_of_lt (epos k)

/-- Per original edge, via the hub-rooted even subsequence. -/
noncomputable def mu : ℝ := exp (sub.lim / 2)

theorem connective_limit :
    Tendsto (fun k : Nat => (evenCount k : ℝ) ^ (1 / (2 * (k : ℝ)))) atTop (𝓝 mu) := by
  apply ((sub.tendsto_lim lower).div_const 2).rexp.congr'
  filter_upwards with k
  rw [rpow_def_of_pos (ep k)]
  unfold entropy
  congr 1
  rw [div_div, mul_comm (k:ℝ), mul_one_div]

variable {t : Tree} {n p q : Nat}

theorem uniform (hc : Correct t n p q) (hp : 0 < p) (hq : 0 < q) (k : Nat) :
    evenCount k * q^k ≤ (12 * (t.atRow 0).weight * q) * p^k := by
  cases k with
  | zero =>
    simp only [evenCount, count, pow_zero, mul_one]
    have := (spec hc hc.root).1
    exact Nat.succ_le_of_lt (by positivity)
  | succ k =>
    have a := Nat.mul_le_mul_right q (even_bound hc k)
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    rw [mul_right_comm (12 * _) q]
    exact a.trans (Nat.le_mul_of_pos_right _ hp)

theorem entropy_le (hc : Correct t n p q) (hp : 0 < p) (hq : 0 < q) :
    sub.lim ≤ log (p:ℝ) - log (q:ℝ) := by
  let D : ℝ := ↑(12 * (t.atRow 0).weight * q)
  have hD : 0 < D := by
    have := (spec hc hc.root).1
    unfold D
    positivity
  have ht : Tendsto (fun k : Nat => log D / (k:ℝ) + (log (p:ℝ) - log (q:ℝ)))
      atTop (𝓝 (log (p:ℝ) - log (q:ℝ))) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := log D)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (log (p:ℝ) - log (q:ℝ))
  apply le_of_tendsto_of_tendsto (sub.tendsto_lim lower) ht
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h0 : 0 < (k:ℝ) := by positivity
  have h : (evenCount k : ℝ) * (q:ℝ)^k ≤ D * (p:ℝ)^k := by
    unfold D
    exact_mod_cast uniform hc hp hq k
  have b := log_le_log (mul_pos (ep _) (by positivity)) h
  rw [log_mul (ep k).ne' (by positivity), log_mul hD.ne' (by positivity),
      log_pow, log_pow] at b
  unfold entropy
  rw [div_le_iff₀ h0, add_mul, div_mul_cancel₀ _ h0.ne']
  linarith

theorem mu_lt (hc : Correct t n p q) (hp : 0 < p) (hq : 0 < q)
    {r : ℝ} (hr : 0 < r) (h : (p:ℝ) < r^2 * q) : mu < r := by
  have h' := Real.log_lt_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow] at h'
  norm_num at h'
  unfold mu
  rw [← Real.exp_log hr, exp_lt_exp]
  linarith [entropy_le hc hp hq]

end Dice
