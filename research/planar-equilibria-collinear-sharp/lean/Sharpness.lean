import Uniform

/-! An open sharp set, with a noncollinearity witness whenever n ≥ 3. -/
noncomputable section
open Filter Topology Set
namespace Sharp
variable {n : ℕ} {a m : Fin n → ℝ} {p : Params n ℂ}

def Good (p : Params n ℂ) := Function.Injective p.1 ∧ ∀ i, 0 < p.2 i

lemma good_near (h : Good p) : ∀ᶠ q in 𝓝 p, Good q := by
  have h1 : ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j → q.1 i ≠ q.1 j := by
    refine eventually_all.mpr (fun i => eventually_all.mpr fun j => ?_)
    by_cases he : i = j
    · simp [he]
    have hc : ContinuousAt (fun q : Params n ℂ => q.1 i - q.1 j) p := by fun_prop
    filter_upwards [hc.eventually_ne (sub_ne_zero.mpr (h.1.ne he))] with q hq _
    exact sub_ne_zero.mp hq
  have h2 : ∀ᶠ q in 𝓝 p, ∀ i, 0 < q.2 i := by
    refine eventually_all.mpr (fun i => ?_)
    have hc : ContinuousAt (fun q : Params n ℂ => q.2 i) p := by fun_prop
    exact hc.eventually (lt_mem_nhds (h.2 i))
  filter_upwards [h1,h2] with q hq hq'
  exact ⟨fun i j e => by_contra (fun hne => hq i j hne e), hq'⟩

/-- Simultaneous continuation gives as many distinct roots as at the base. -/
lemma persistence (S : Set ℂ) (hf : S.Finite)
    (h : ∀ z ∈ S, ∃ g : Params n ℂ → ℂ, g p = z ∧ ContinuousAt g p ∧
      ∀ᶠ q in 𝓝 p, g q ∈ physical q) :
    ∀ᶠ q in 𝓝 p, S.encard ≤ (physical q).encard := by
  choose! g he hc hg using h
  have h1 : ∀ᶠ q in 𝓝 p, ∀ z ∈ S, g z q ∈ physical q := (eventually_all_finite hf).mpr hg
  have h2 : ∀ᶠ q in 𝓝 p, ∀ x ∈ S, ∀ y ∈ S, g x q = g y q → x = y := by
    refine (eventually_all_finite hf).mpr fun x hx => (eventually_all_finite hf).mpr fun y hy => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ _ => hxy
    have hn : g x p - g y p ≠ 0 := by rw [he x hx, he y hy]; exact sub_ne_zero.mpr hxy
    filter_upwards [((hc x hx).sub (hc y hy)).eventually_ne hn] with q hq e
    exact False.elim (hq (sub_eq_zero.mpr e))
  filter_upwards [h1,h2] with q hq hq'
  exact encard_le_encard_of_injOn (f := fun z => g z q) (fun _ hz => hq _ hz)
    (fun _ hx _ hy => hq' _ hx _ hy)

theorem sharp_near (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (h : (roots a m).encard = n + 3) (hs : ∀ b, ¬Special a m b 0) :
    ∀ᶠ q in 𝓝 (lineParams a m), Good q ∧ (physical q).encard = n + 3 := by
  have he := (plane_count (a := a) (m := m)).trans h
  have hf := finite_of_encard_eq_coe (k := n+3) (by push_cast; exact he)
  have hp := persistence _ hf (p := lineParams a m)
    (fun _ hz => (simple_graph ha hm hn hz (fun b hb => False.elim (hs b hb))).2)
  obtain ⟨U, hu, hx, hc⟩ := uniform_bound ha hm hn
  have hg : Good (lineParams a m) := ⟨Complex.ofReal_injective.comp ha.injective, hm⟩
  filter_upwards [good_near hg, hp, hu.mem_nhds hx] with q hq hq' hU
  exact ⟨hq, le_antisymm (hc q hU) (he.symm.le.trans hq')⟩

def area (i j k : Fin n) (p : Params n ℂ) :=
  ((p.1 j).re - (p.1 i).re) * ((p.1 k).im - (p.1 i).im) -
  ((p.1 k).re - (p.1 i).re) * ((p.1 j).im - (p.1 i).im)

def Spans (p : Params n ℂ) := ∃ i j k, area i j k p ≠ 0

lemma spans_open : IsOpen {p : Params n ℂ | Spans p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨i, j, k, hk⟩
  have hc : ContinuousAt (area i j k) p := by unfold area; fun_prop
  exact (hc.eventually_ne hk).mono (fun _ h => ⟨i,j,k,h⟩)

lemma move_one (ha : StrictMono a) (hn : 3 ≤ n)
    (U : Set (Params n ℂ)) (hu : IsOpen U) (h : lineParams a m ∈ U) :
    ∃ q ∈ U, Spans q := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i < j := by simp [i,j]
  have hjk : j < k := by simp [j,k]
  let f : ℝ → Params n ℂ := fun t =>
    (fun l => if l = k then pt (a l) t else (a l : ℂ), m)
  have h0 : f 0 = lineParams a m := by simp [f, lineParams]
  have hc : ContinuousAt f 0 := by
    apply ContinuousAt.prodMk _ continuousAt_const
    apply continuousAt_pi.mpr
    intro l
    by_cases hl : l = k
    · simp only [hl, if_true]
      exact (pt_smooth contDiffAt_const contDiffAt_id).continuousAt
    · simp only [if_neg hl]
      exact continuousAt_const
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ U :=
    (hc.eventually (hu.eventually_mem (h0.symm ▸ h))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hU, ht⟩ := (ht.and self_mem_nhdsWithin).exists
  refine ⟨f t, hU, i, j, k, ?_⟩
  have hne := sub_ne_zero.mpr (ha hij).ne'
  have ht' : t ≠ 0 := (show 0 < t from ht).ne'
  simp [area, f, (hij.trans hjk).ne, hjk.ne, hne, ht']

/-- All sizes, full-dimensional open set, with nonzero triangle area for n ≥ 3. -/
theorem open_sharpness (hn : 2 ≤ n) :
    ∃ U : Set (Params n ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, Good p ∧ (physical p).encard = n + 3 ∧ (3 ≤ n → Spans p) := by
  obtain ⟨a, ha, ⟨m, hm, h, hs⟩, _⟩ := sharp_and_singular hn
  let U := interior {q : Params n ℂ | Good q ∧ (physical q).encard = n + 3}
  have hp : lineParams a m ∈ U := mem_interior_iff_mem_nhds.mpr (sharp_near ha hm hn h hs)
  have hU (p) (hu : p ∈ U) : Good p ∧ (physical p).encard = n + 3 := interior_subset (s := {q : Params n ℂ | Good q ∧ (physical q).encard = n + 3}) hu
  by_cases h3 : 3 ≤ n
  · obtain ⟨q, hq, hg⟩ := move_one ha h3 U isOpen_interior hp
    refine ⟨U ∩ {p | Spans p}, isOpen_interior.inter spans_open, ⟨q, hq, hg⟩, ?_⟩
    exact fun p hu => ⟨(hU p hu.1).1, (hU p hu.1).2, fun _ => hu.2⟩
  · exact ⟨U, isOpen_interior, ⟨_, hp⟩, fun p hu =>
      ⟨(hU p hu).1, (hU p hu).2, fun hn => False.elim (h3 hn)⟩⟩

#print axioms open_sharpness
end Sharp
