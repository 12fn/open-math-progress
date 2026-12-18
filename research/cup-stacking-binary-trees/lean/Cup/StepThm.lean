/-
The Step Theorem (milestone M5; proof.md, Theorem 7.2): from good states of all weights in `[1000, h)` to a good
state of weight `h`.  This file does Step 5 (the certificate) and the bookkeeping; the arithmetical content
(Steps 1-4 and 6, with (N1)-(N7) and Lemma 6.1) is the hypothesis `StepArith`, proved in `StepArith.lean`.
-/
import Cup.Mix
import Cup.StepIface

namespace Cup

/-- Definition 7.1: a state `(v, l, n)` is good if `4 l ≤ v + 16` and every kind fraction is within `1/5000`
of `1/4`. -/
def Good (v l : ℕ) (n : V4) : Prop := 4 * l ≤ v + 16 ∧ KindGood n.get

/-- There is a good state of weight `v`. -/
def GoodState (v : ℕ) : Prop := ∃ (l : ℕ) (n : V4), IsState v l n ∧ Good v l n

theorem KindGood.congr {n n' : ℕ → ℕ} (h : KindGood n) (e : ∀ k < 4, n' k = n k) : KindGood n' := by
  intro k hk
  have := h k hk
  have e0 := e 0 (by norm_num)
  have e1 := e 1 (by norm_num)
  have e2 := e 2 (by norm_num)
  have e3 := e 3 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this ⊢
  rw [e k hk, e0, e1, e2, e3]
  exact this

theorem KindGood.scale {n : ℕ → ℕ} (h : KindGood n) (a : ℕ) : KindGood (fun k => a * n k) := by
  intro k hk
  have := h k hk
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this ⊢
  push_cast
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have e : 4 * ((a : ℤ) * n k) - (a * n 0 + a * n 1 + a * n 2 + a * n 3)
      = a * (4 * (n k : ℤ) - ((n 0 : ℤ) + n 1 + n 2 + n 3)) := by ring
  rw [e, abs_mul, abs_of_nonneg ha]
  nlinarith [mul_le_mul_of_nonneg_left this ha]

theorem list_range_sum (f : ℕ → ℕ) : ∀ n : ℕ, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_range_sum f n, Finset.sum_range_succ]
    simp

theorem stepData_facts (h : ℕ) (hh : 4 ≤ h) :
    h % 4 < 4 ∧ 1 ≤ stepD (h % 4) ∧ stepD (h % 4) ≤ 4 ∧ (h - stepD (h % 4)) % 4 = 0 ∧ stepM (h % 4) ≤ 6 := by
  have hr : h % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hm : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3 := by omega
  rcases hm with e | e | e | e
  · rw [e]; exact ⟨by norm_num, by decide, by decide, by show (h - 4) % 4 = 0; omega, by decide⟩
  · rw [e]; exact ⟨by norm_num, by decide, by decide, by show (h - 1) % 4 = 0; omega, by decide⟩
  · rw [e]; exact ⟨by norm_num, by decide, by decide, by show (h - 2) % 4 = 0; omega, by decide⟩
  · rw [e]; exact ⟨by norm_num, by decide, by decide, by show (h - 3) % 4 = 0; omega, by decide⟩

theorem pairEdges_mem {r : ℕ} {e : PEdge} (he : e ∈ pairEdges r) :
    e.c < stepM r ∧ e.c' < stepM r ∧ e.i ≤ 3 ∧ e.j ≤ 3 ∧ e.i + stepD r = e.c + e.c' ∧ e.j % 2 = e.c % 2 := by
  simp only [pairEdges, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
  obtain ⟨c, hc, c', hc', j, hj, he⟩ := he
  split_ifs at he with hcond
  · simp only [Option.some.injEq] at he
    subst he
    simp only
    omega

/-- **Theorem 7.2 (Step Theorem)**, given the arithmetical statement `StepArith`. -/
theorem step_theorem (ha : StepArith) (h : ℕ) (hh : 2008 ≤ h)
    (hprev : ∀ v : ℕ, 1000 ≤ v → v < h → GoodState v) : GoodState h := by
  obtain ⟨hr, hd1, hd4, hmod, hm6⟩ := stepData_facts h (by omega)
  set r := h % 4 with hr_def
  set d := stepD r with hd_def
  set mm := stepM r with hmm_def
  set v0 := (h - d) / 2 with hv0_def
  have hv0 : 1002 ≤ v0 := by omega
  have hev : Even v0 := by
    rw [Nat.even_iff]; omega
  have hh_eq : h = 2 * v0 + d := by omega
  -- the good states of the classes
  have hg : ∀ c : ℕ, ∃ (l : ℕ) (n : V4), c < mm → IsState (v0 + c) l n ∧ Good (v0 + c) l n := by
    intro c
    by_cases hc : c < mm
    · obtain ⟨l, n, h1, h2⟩ := hprev (v0 + c) (by omega) (by omega)
      exact ⟨l, n, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, ⟨0, 0, 0, 0⟩, fun h' => absurd h' hc⟩
  choose lc nc hlc using hg
  set l := (Finset.range mm).sup lc with hl_def
  have hlcl : ∀ c < mm, lc c ≤ l := fun c hc => Finset.le_sup (Finset.mem_range.mpr hc)
  have hlc3 : ∀ c < mm, 3 ≤ lc c := fun c hc => (hlc c hc).1.2.1
  have hlub2 : l + 21 ≤ v0 / 2 := by
    have : l ≤ (v0 + 21) / 4 := by
      apply Finset.sup_le
      intro c hc
      have hc' := Finset.mem_range.mp hc
      have := (hlc c hc').2.1
      omega
    omega
  -- the input of the arithmetical statement
  have hmass : ∀ c < mm, ∑ k ∈ Finset.range 4, 2 ^ (l - lc c) * (nc c).get k * (v0 + c - k) = 15 * 2 ^ (l - 3) := by
    intro c hc
    have h1 := (hlc c hc).1.mass
    have h2 : l - 3 = (l - lc c) + (lc c - 3) := by have := hlcl c hc; have := hlc3 c hc; omega
    rw [h2, pow_add]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, V4.get, Nat.sub_zero]
    calc _ = 2 ^ (l - lc c) * ((nc c).n0 * (v0 + c) + (nc c).n1 * (v0 + c - 1) + (nc c).n2 * (v0 + c - 2)
            + (nc c).n3 * (v0 + c - 3)) := by ring
      _ = _ := by rw [h1]; ring
  have hgood : ∀ c < mm, KindGood (fun k => 2 ^ (l - lc c) * (nc c).get k) :=
    fun c hc => (hlc c hc).2.2.scale _
  obtain ⟨t, x, ht1, _, hAx, hF⟩ := ha r v0 (15 * 2 ^ (l - 3)) (fun c k => 2 ^ (l - lc c) * (nc c).get k) hr hv0 hev
    (by positivity) hmass hgood
  -- Step 5: the certificate
  let m : MixCert := ⟨h, v0, d, l, 20, v0 / 2 + 4, (List.range mm).map fun c => ⟨c, lc c, nc c, t c⟩,
    (pairEdges r).map fun e => ⟨e.c, e.i, e.c', e.j, x e⟩⟩
  have hmv0 : m.v0 = v0 := rfl
  have hmd : m.d = d := rfl
  have hml : m.l = l := rfl
  have hmN : m.N = 20 := rfl
  have hmtop : m.top = v0 / 2 + 4 := rfl
  have hlen : m.comps.length = mm := by simp [m]
  have hcompc : ∀ c < mm, m.comp c = ⟨c, lc c, nc c, t c⟩ := by
    intro c hc
    simp [MixCert.comp, m, List.getD_eq_getElem?_getD, hc]
  have hfilt : ∀ q : PEdge → Bool, ((m.pairs.filter fun p => q ⟨p.c, p.i, p.c', p.j⟩).map MPair.x).sum
      = (((pairEdges r).filter q).map x).sum := by
    intro q
    simp [m, List.filter_map, List.map_map, Function.comp_def]
  have hv : m.Valid := by
    refine ⟨hh_eq, by show 4 ≤ h; omega, by show l + 20 ≤ v0 / 2 + 4; omega, by show v0 / 2 + 4 ≤ h; omega, ?_, ?_, ?_, ?_⟩
    · show (((List.range mm).map fun c => (⟨c, lc c, nc c, t c⟩ : Comp)).map Comp.t).sum = 2 ^ 20
      rw [List.map_map, ← ht1, ← list_range_sum]
      rfl
    · intro cp hcp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcp
      exact hlcl c (List.mem_range.mp hc)
    · intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := pairEdges_mem he
      have hev2 := Nat.even_iff.mp hev
      simp only [hlen, MixCert.lam, hcompc e.c e1, hcompc e.c' e2, hmv0, hmd, hml, hmN, hmtop]
      refine ⟨e1, e2, e3, e4, e5, ?_, ?_, ?_, ?_⟩ <;> omega
    · intro c hc k hk
      rw [hlen] at hc
      have h1 := hfilt (fun e => decide (e.c = c ∧ e.i = k))
      have h2 := hfilt (fun e => decide (e.c' = c ∧ e.j = k))
      simp only at h1 h2
      rw [h1, h2, hcompc c hc, hAx c hc k hk]
      ring
  have hst : ∀ cp ∈ m.comps, IsState (m.v0 + cp.s) cp.l cp.n := by
    intro cp hcp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcp
    exact (hlc c (List.mem_range.mp hc)).1
  have hres := mix_lemma m hv hst
  -- Step 6: the new state is good
  refine ⟨v0 / 2 + 4, m.out, hres, by omega, ?_⟩
  have hF' : ∀ j, m.F j = (((pairEdges r).filter fun e => e.j = j).map x).sum := by
    intro j
    have := hfilt (fun e => decide (e.j = j))
    simpa [MixCert.F] using this
  refine (hF.scale (2 ^ (m.top - (m.l + m.N)))).congr ?_
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;> simp [MixCert.out, V4.get, hF']

end Cup
