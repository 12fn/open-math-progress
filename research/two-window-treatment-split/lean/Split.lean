import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order
import Table

open Finset

namespace Split

/-! ### Part 1. The cutoff argument (Theorem 2.7(i)) for an arbitrary differentiable objective -/

/-- Budget `tot`, cap `c`, nonnegative entries: conditions (5) and (6) of the source. -/
def Feasible {N : ℕ} (c tot : ℝ) : Set (Fin N → ℝ) :=
  {a | (∀ i, 0 ≤ a i ∧ a i ≤ c) ∧ ∑ i, a i ≤ tot}

/-- Every entry is `0` or the cap. -/
def OnOff {N : ℕ} (c : ℝ) (a : Fin N → ℝ) : Prop := ∀ i, a i = 0 ∨ a i = c

variable {N : ℕ} {c tot : ℝ} {e : (Fin N → ℝ) → ℝ} {e' : (Fin N → ℝ) →L[ℝ] ℝ} {a : Fin N → ℝ}

/-- At a minimizer the derivative is nonnegative towards every feasible point. -/
lemma deriv_nonneg_of_dir (hd : HasFDerivAt e e' a) (hmin : IsMinOn e (Feasible c tot) a)
    (z : Fin N → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ t, 0 < t → t < δ → a + t • z ∈ Feasible c tot) : 0 ≤ e' z := by
  have hline : HasDerivAt (fun t : ℝ => a + t • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add a
  have hc : HasDerivAt (fun t : ℝ => e (a + t • z)) (e' z) 0 := by
    have hd' : HasFDerivAt e e' (a + (0 : ℝ) • z) := by simpa using hd
    exact hd'.comp_hasDerivAt (0 : ℝ) hline
  by_contra hneg
  push Not at hneg
  have hs := hc.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hs
  have h1 := hs.eventually (gt_mem_nhds hneg)
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < δ :=
    nhdsWithin_le_nhds (gt_mem_nhds hδ)
  have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and h3)).exists
  have hle : e a ≤ e (a + t • z) := hmin (hz t ht3 ht2)
  rw [slope_def_field] at ht1
  have : 0 ≤ (e (a + t • z) - e (a + (0 : ℝ) • z)) / (t - 0) := by
    apply div_nonneg _ (by linarith)
    simpa using hle
  linarith

/-- If the partial derivatives are negative and there is a strict gap after a set `I` of
`m = tot / c` indices, the minimizer is `c` on `I` and `0` elsewhere. -/
theorem onOff_of_gap (I : Finset (Fin N)) (htot : tot = #I * c)
    (ha : a ∈ Feasible c tot) (hd : HasFDerivAt e e' a)
    (hmin : IsMinOn e (Feasible c tot) a)
    (hneg : ∀ i, e' (Pi.single i 1) < 0)
    (hgap : ∀ i ∈ I, ∀ j ∉ I, e' (Pi.single i 1) < e' (Pi.single j 1)) :
    (∀ i ∈ I, a i = c) ∧ ∀ j ∉ I, a j = 0 := by
  obtain ⟨hbox, hsum⟩ := ha
  -- no exchange from `j ∉ I` to `i ∈ I` is possible
  have key : ∀ i ∈ I, ∀ j ∉ I, a i < c → a j = 0 := by
    intro i hi j hj hic
    by_contra hj0
    have hjpos : 0 < a j := lt_of_le_of_ne (hbox j).1 (Ne.symm hj0)
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have := deriv_nonneg_of_dir hd hmin (Pi.single i 1 - Pi.single j 1)
      (δ := min (c - a i) (a j)) (lt_min (by linarith) hjpos) (by
        intro t ht htd
        have t1 := lt_of_lt_of_le htd (min_le_left _ _)
        have t2 := lt_of_lt_of_le htd (min_le_right _ _)
        refine ⟨fun k => ?_, ?_⟩
        · have hk := hbox k
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
          split_ifs with h1 h2 h2
          · exact absurd (h1.symm.trans h2) hij
          · subst h1; constructor <;> linarith
          · subst h2; constructor <;> linarith
          · constructor <;> linarith
        · simpa [sum_add_distrib, ← mul_sum, sum_sub_distrib] using hsum)
    rw [map_sub] at this
    linarith [hgap i hi j hj]
  -- the budget is used up
  have full : ∑ i, a i = tot ∨ ∀ i, a i = c := by
    by_contra h
    push Not at h
    obtain ⟨h1, i, hi⟩ := h
    have hslack : 0 < tot - ∑ i, a i := by
      have := lt_of_le_of_ne hsum h1; linarith
    have hic : a i < c := lt_of_le_of_ne (hbox i).2 hi
    have := deriv_nonneg_of_dir hd hmin (Pi.single i 1)
      (δ := min (c - a i) (tot - ∑ i, a i)) (lt_min (by linarith) hslack) (by
        intro t ht htd
        have t1 := lt_of_lt_of_le htd (min_le_left _ _)
        have t2 := lt_of_lt_of_le htd (min_le_right _ _)
        refine ⟨fun k => ?_, ?_⟩
        · have hk := hbox k
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs with h1
          · subst h1; constructor <;> linarith
          · constructor <;> linarith
        · simp only [Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← smul_sum]
          simp only [sum_pi_single', mem_univ, if_true, smul_eq_mul]
          linarith)
    linarith [hneg i]
  have split := sum_add_sum_compl I a
  have hIc : ∑ i ∈ I, a i ≤ #I * c := by
    simpa using sum_le_card_nsmul I a c (fun i _ => (hbox i).2)
  have hIcn : 0 ≤ ∑ i ∈ Iᶜ, a i := sum_nonneg fun i _ => (hbox i).1
  have zero_off : (∑ i ∈ Iᶜ, a i = 0) → ∀ j ∉ I, a j = 0 := fun h j hj =>
    (sum_eq_zero_iff_of_nonneg (fun i _ => (hbox i).1)).1 h j (mem_compl.2 hj)
  have capped : (∀ i ∈ I, a i = c) → (∀ i ∈ I, a i = c) ∧ ∀ j ∉ I, a j = 0 := by
    intro h
    refine ⟨h, zero_off ?_⟩
    have : ∑ i ∈ I, a i = #I * c := by rw [sum_congr rfl h]; simp
    linarith
  by_cases hall : ∀ i ∈ I, a i = c
  · exact capped hall
  · push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    have hlt : a i < c := lt_of_le_of_ne (hbox i).2 hne
    have off := key i hi
    have h0 : ∑ j ∈ Iᶜ, a j = 0 := sum_eq_zero fun j hj => off j (mem_compl.1 hj) hlt
    have hstrict : ∑ i ∈ I, a i < #I * c := by
      have := sum_lt_sum (fun k (_ : k ∈ I) => (hbox k).2) ⟨i, hi, hlt⟩
      simpa using this
    rcases full with h | h
    · linarith
    · exact absurd (h i) hne

/-- If a feasible point beats every feasible on/off point, a minimizer with negative partial
derivatives has no strict gap after any `m` indices. This is case (ii) of Theorem 2.7. -/
theorem tie_of_better (m : ℕ) (htot : tot = m * c)
    (ha : a ∈ Feasible c tot) (hd : HasFDerivAt e e' a)
    (hmin : IsMinOn e (Feasible c tot) a)
    (hneg : ∀ i, e' (Pi.single i 1) < 0)
    (x : Fin N → ℝ) (hx : x ∈ Feasible c tot)
    (hbetter : ∀ v ∈ Feasible c tot, OnOff c v → e x < e v) :
    ¬ OnOff c a ∧ ∀ I : Finset (Fin N), #I = m →
      ∃ i ∈ I, ∃ j ∉ I, e' (Pi.single j 1) ≤ e' (Pi.single i 1) := by
  have hno : ¬ OnOff c a := fun h => absurd (hmin hx) (not_le.2 (hbetter a ha h))
  refine ⟨hno, fun I hI => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := onOff_of_gap I (by rw [hI, htot]) ha hd hmin hneg h
  exact hno fun i => by
    by_cases hi : i ∈ I
    · exact Or.inr (h1 i hi)
    · exact Or.inl (h2 i hi)

/-! ### Part 2. The thirty-day table -/

/-- Lower one-day comparison map (`true`: amount 3, `false`: amount 0). -/
def low : Bool → ℚ × ℚ → ℚ × ℚ
  | true, n =>
    let y1 := stay1 * n.1
    let y2 := stay2 * n.2
    let q := growShort / (1 + (growShort - 1) * (y1 + y2))
    (q * ((1 - mixHigh) * y1 + mixShort * y2), q * ((1 - mixHigh) * y2 + mixShort * y1))
  | false, n =>
    let q := growLow / (1 + (growLow - 1) * (n.1 + n.2))
    (q * ((1 - mixHigh) * n.1 + mixLow * n.2), q * ((1 - mixHigh) * n.2 + mixLow * n.1))

/-- Upper comparison map for a window of amount 2. -/
def highWin (n : ℚ × ℚ) : ℚ × ℚ :=
  (growWin * (keep1 * n.1 + cross * n.2), growWin * (keep2 * n.2 + cross * n.1))

/-- Upper one-day comparison map for amount 2. -/
def high (n : ℚ × ℚ) : ℚ × ℚ :=
  let y1 := (highWin n).1
  let y2 := (highWin n).2
  let q := growHigh / (1 + (growHigh - 1) * (y1 + y2))
  (q * ((1 - mixShort) * y1 + mixHigh * y2), q * ((1 - mixShort) * y2 + mixHigh * y1))

def scaleQ (s : ℕ × ℕ) : ℚ × ℚ := (s.1 / 10000000, s.2 / 10000000)

/-- States the comparison maps are used on. -/
def Region (n : ℚ × ℚ) : Prop := 0 < n.1 ∧ 0 < n.2 ∧ n.1 + n.2 ≤ 1

instance : DecidablePred Region := fun n => by unfold Region; infer_instance

def states (d k : ℕ) : List (ℕ × ℕ) := (table.getD d []).getD k []

/-- Each listed state, after either kind of day, stays above some state listed for the next day. -/
def Covered : Prop := ∀ d ∈ List.range 30, ∀ k ∈ List.range (min d 20 + 1), ∀ s ∈ states d k,
  Region (scaleQ s) ∧ ∀ b ∈ [true, false], k + b.toNat ≤ 20 →
    ∃ t ∈ states (d + 1) (k + b.toNat),
      (scaleQ t).1 ≤ (low b (scaleQ s)).1 ∧ (scaleQ t).2 ≤ (low b (scaleQ s)).2

set_option maxRecDepth 100000 in
theorem covered : Covered := by unfold Covered; decide +kernel

theorem start_covered : ∃ t ∈ states 0 0, (scaleQ t).1 ≤ 1 / 2 ∧ (scaleQ t).2 ≤ 1 / 2 := by
  decide +kernel

theorem final_total : ∀ k ∈ List.range 21, ∀ s ∈ states 30 k,
    22683 / 10000000 ≤ (scaleQ s).1 + (scaleQ s).2 := by decide +kernel

/-- Upward rounding to a multiple of `10^-9`, to keep the iteration small. -/
def ceilQ (x : ℚ) : ℚ := (⌈x * 1000000000⌉ : ℤ) / 1000000000

def highR (n : ℚ × ℚ) : ℚ × ℚ := (ceilQ (high n).1, ceilQ (high n).2)

theorem even_total : (∀ d ∈ List.range 30, Region (highR^[d] (1 / 2, 1 / 2)) ∧
      Region (highWin (highR^[d] (1 / 2, 1 / 2)))) ∧
    (highR^[30] (1 / 2, 1 / 2)).1 + (highR^[30] (1 / 2, 1 / 2)).2 < 19641 / 10000000 := by
  decide +kernel

lemma le_ceilQ (x : ℚ) : x ≤ ceilQ x := by
  unfold ceilQ
  rw [le_div_iff₀ (by norm_num)]
  exact Int.le_ceil _

noncomputable def toR (n : ℚ × ℚ) : ℝ × ℝ := (n.1, n.2)

/-- What the ODE has to supply about the true one-day maps: amounts 3, 0 (`Φ`) and 2 (`Ψ`). -/
structure DayMaps (Φ : Bool → ℝ × ℝ → ℝ × ℝ) (Ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- the positive part of the unit simplex is preserved -/
  inv : ∀ b n, 0 < n.1 → 0 < n.2 → n.1 + n.2 ≤ 1 →
    0 < (Φ b n).1 ∧ 0 < (Φ b n).2 ∧ (Φ b n).1 + (Φ b n).2 ≤ 1
  inv' : ∀ n, 0 < n.1 → 0 < n.2 → n.1 + n.2 ≤ 1 →
    0 < (Ψ n).1 ∧ 0 < (Ψ n).2 ∧ (Ψ n).1 + (Ψ n).2 ≤ 1
  /-- the flow is order preserving -/
  mono : ∀ b x y, 0 < x.1 → 0 < x.2 → x ≤ y → y.1 + y.2 ≤ 1 → Φ b x ≤ Φ b y
  mono' : ∀ x y, 0 < x.1 → 0 < x.2 → x ≤ y → y.1 + y.2 ≤ 1 → Ψ x ≤ Ψ y
  lower : ∀ b n, Region n → toR (low b n) ≤ Φ b (toR n)
  upper : ∀ n, Region n → Region (highWin n) → Ψ (toR n) ≤ toR (high n)

variable {Φ : Bool → ℝ × ℝ → ℝ × ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}

/-- State after the days in `l`, most recent day first. -/
noncomputable def after (Φ : Bool → ℝ × ℝ → ℝ × ℝ) : List Bool → ℝ × ℝ
  | [] => (1 / 2, 1 / 2)
  | b :: l => Φ b (after Φ l)

lemma toR_mono {x y : ℚ × ℚ} (h1 : x.1 ≤ y.1) (h2 : x.2 ≤ y.2) : toR x ≤ toR y :=
  ⟨by simpa [toR] using h1, by simpa [toR] using h2⟩

lemma after_region (h : DayMaps Φ Ψ) (l : List Bool) :
    0 < (after Φ l).1 ∧ 0 < (after Φ l).2 ∧ (after Φ l).1 + (after Φ l).2 ≤ 1 := by
  induction l with
  | nil => norm_num [after]
  | cons b l ih => exact h.inv b _ ih.1 ih.2.1 ih.2.2

lemma above_table (h : DayMaps Φ Ψ) (l : List Bool) (hl : l.length ≤ 30)
    (hk : l.count true ≤ 20) :
    ∃ t ∈ states l.length (l.count true), toR (scaleQ t) ≤ after Φ l := by
  induction l with
  | nil =>
    obtain ⟨t, ht, h1, h2⟩ := start_covered
    refine ⟨t, ht, ?_, ?_⟩
    · have : ((scaleQ t).1 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
      simpa [toR, after] using this
    · have : ((scaleQ t).2 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h2
      simpa [toR, after] using this
  | cons b l ih =>
    have hc : (b :: l).count true = l.count true + b.toNat := by cases b <;> simp
    rw [List.length_cons] at hl
    rw [hc] at hk
    obtain ⟨s, hs, hle⟩ := ih (by omega) (by omega)
    have hcl := List.count_le_length (a := true) (l := l)
    obtain ⟨hreg, hcov⟩ := covered l.length (List.mem_range.2 (by omega)) (l.count true)
      (List.mem_range.2 (by omega)) s hs
    obtain ⟨t, ht, h1, h2⟩ := hcov b (by cases b <;> simp) hk
    refine ⟨t, by rw [hc, List.length_cons]; exact ht, ?_⟩
    have hr := after_region h l
    calc toR (scaleQ t) ≤ toR (low b (scaleQ s)) := toR_mono h1 h2
      _ ≤ Φ b (toR (scaleQ s)) := h.lower b _ hreg
      _ ≤ Φ b (after Φ l) := h.mono b _ _ (by simpa [toR] using hreg.1)
          (by simpa [toR] using hreg.2.1) hle hr.2.2

lemma even_region (h : DayMaps Φ Ψ) (d : ℕ) :
    0 < (Ψ^[d] (1 / 2, 1 / 2)).1 ∧ 0 < (Ψ^[d] (1 / 2, 1 / 2)).2 ∧
      (Ψ^[d] (1 / 2, 1 / 2)).1 + (Ψ^[d] (1 / 2, 1 / 2)).2 ≤ 1 := by
  induction d with
  | zero => norm_num
  | succ d ih => rw [Function.iterate_succ_apply']; exact h.inv' _ ih.1 ih.2.1 ih.2.2

lemma even_below (h : DayMaps Φ Ψ) (d : ℕ) (hd : d ≤ 30) :
    Ψ^[d] (1 / 2, 1 / 2) ≤ toR (highR^[d] (1 / 2, 1 / 2)) := by
  induction d with
  | zero => constructor <;> simp [toR]
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hreg, hwin⟩ := even_total.1 d (List.mem_range.2 (by omega))
    have hr := even_region h d
    calc Ψ (Ψ^[d] (1 / 2, 1 / 2)) ≤ Ψ (toR (highR^[d] (1 / 2, 1 / 2))) :=
          h.mono' _ _ hr.1 hr.2.1 (ih (by omega))
            (by have := hreg.2.2; simp only [toR]; exact_mod_cast this)
      _ ≤ toR (high (highR^[d] (1 / 2, 1 / 2))) := h.upper _ hreg hwin
      _ ≤ toR (highR (highR^[d] (1 / 2, 1 / 2))) := toR_mono (le_ceilQ _) (le_ceilQ _)

/-- Thirty days of amount 2 end strictly below every sequence of thirty amounts 0 or 3
with at most twenty 3s, given the one-day facts in `DayMaps`. -/
theorem even_beats_onOff (h : DayMaps Φ Ψ) (l : List Bool) (hl : l.length = 30)
    (hk : l.count true ≤ 20) :
    (Ψ^[30] (1 / 2, 1 / 2)).1 + (Ψ^[30] (1 / 2, 1 / 2)).2 < (after Φ l).1 + (after Φ l).2 := by
  obtain ⟨t, ht, hle⟩ := above_table h l (by omega) hk
  rw [hl] at ht
  have h1 : ((22683 / 10000000 : ℚ) : ℝ) ≤ (((scaleQ t).1 + (scaleQ t).2 : ℚ) : ℝ) :=
    Rat.cast_le.2 (final_total _ (List.mem_range.2 (by omega)) t ht)
  have h2 : (((highR^[30] (1 / 2, 1 / 2)).1 + (highR^[30] (1 / 2, 1 / 2)).2 : ℚ) : ℝ) <
      ((19641 / 10000000 : ℚ) : ℝ) := Rat.cast_lt.2 even_total.2
  have h3 := even_below h 30 le_rfl
  have h4 := h3.1
  have h5 := h3.2
  have h6 := hle.1
  have h7 := hle.2
  simp only [toR] at h4 h5 h6 h7
  push_cast at h1 h2
  linarith

end Split

#print axioms Split.tie_of_better
#print axioms Split.even_beats_onOff
