/-
The Mix Lemma (milestone M4): mix certificates (Definition 4.3), Lemma M, and a verified checker.
-/
import Cup.Cert

namespace Cup

/-- A component `(s_c, l_c, n^c, t_c)` of a mix certificate: a state of weight `v0 + s_c` at level `l_c` with
kind vector `n^c`, used in `t_c` of the `2^N` subtrees. -/
structure Comp where
  s : ℕ
  l : ℕ
  n : V4
  t : ℕ

/-- A pair `(c, i, c', j, x)`: `x` objects of component `c` and kind `i` (movers) jump onto `x` objects of
component `c'` and kind `j` (receivers). -/
structure MPair where
  c : ℕ
  i : ℕ
  c' : ℕ
  j : ℕ
  x : ℕ

/-- The data of a mix certificate (Definition 4.3). -/
structure MixCert where
  h : ℕ
  v0 : ℕ
  d : ℕ
  l : ℕ
  N : ℕ
  top : ℕ
  comps : List Comp
  pairs : List MPair

namespace MixCert

variable (m : MixCert)

/-- The component with index `c`. -/
def comp (c : ℕ) : Comp := m.comps.getD c ⟨0, 0, ⟨0, 0, 0, 0⟩, 0⟩

/-- The level `lam = (v0 + s_c + j) / 2` of a pair. -/
def lam (p : MPair) : ℕ := (m.v0 + (m.comp p.c).s + p.j) / 2

/-- `F_j`: the number of pairs with receiver kind `j`. -/
def F (j : ℕ) : ℕ := ((m.pairs.filter fun p => p.j = j).map MPair.x).sum

/-- The output vector `F * 2^(top - L0)`, `L0 = l + N`. -/
def out : V4 :=
  ⟨2 ^ (m.top - (m.l + m.N)) * m.F 0, 2 ^ (m.top - (m.l + m.N)) * m.F 1, 2 ^ (m.top - (m.l + m.N)) * m.F 2,
    2 ^ (m.top - (m.l + m.N)) * m.F 3⟩

/-- Validity of a mix certificate: the arithmetical conditions of Definition 4.3 (the condition that the
components are states is a separate hypothesis of Lemma M).  Differences to the text: `x ≥ 1`, `t_c ≥ 1` are not
required (not needed); `4 ≤ h` and `L0 ≤ top` are required explicitly (in the text they follow from `v0 ≥ 4`
and from the existence of a pair). -/
structure Valid : Prop where
  h_eq : m.h = 2 * m.v0 + m.d
  h4 : 4 ≤ m.h
  top_ge : m.l + m.N ≤ m.top
  top_le : m.top ≤ m.h
  tsum : (m.comps.map Comp.t).sum = 2 ^ m.N
  lev : ∀ cp ∈ m.comps, cp.l ≤ m.l
  pair : ∀ p ∈ m.pairs, p.c < m.comps.length ∧ p.c' < m.comps.length ∧ p.i ≤ 3 ∧ p.j ≤ 3 ∧
    p.i + m.d = (m.comp p.c).s + (m.comp p.c').s ∧ (m.v0 + (m.comp p.c).s + p.j) % 2 = 0 ∧
    m.l + m.N + 1 ≤ m.lam p ∧ m.lam p ≤ m.top ∧ p.i < m.v0 + (m.comp p.c).s
  used : ∀ c < m.comps.length, ∀ k < 4,
    ((m.pairs.filter fun p => p.c = c ∧ p.i = k).map MPair.x).sum +
      ((m.pairs.filter fun p => p.c' = c ∧ p.j = k).map MPair.x).sum
      = (m.comp c).t * 2 ^ (m.l - (m.comp c).l) * (m.comp c).n.get k

/-- The type of the movers of a pair. -/
def mv (p : MPair) : ℕ × ℕ := (m.v0 + (m.comp p.c).s - p.i, p.i)

/-- The type of the receivers of a pair. -/
def rcv (p : MPair) : ℕ × ℕ := (m.v0 + (m.comp p.c').s - p.j, p.j)

/-- The step of the level game given by a pair, with `x * u` receivers in each half. -/
def sd (u : ℕ) (p : MPair) : SD := ⟨m.mv p, m.v0 + (m.comp p.c').s - p.j, p.j, 1, p.x * u⟩

/-- Objects used by a list of pairs (per set `S(q)`). -/
noncomputable def Ub (ps : List MPair) : Pop :=
  (ps.map fun p => Finsupp.single (m.rcv p) p.x + Finsupp.single (m.mv p) p.x).sum

/-- Objects made by a list of pairs (per set `S(q)`). -/
noncomputable def Mb (ps : List MPair) : Pop := (ps.map fun p => Finsupp.single (m.h - p.j, p.j) p.x).sum

theorem usedL_sd (u : ℕ) : ∀ ps : List MPair, usedL (ps.map (m.sd u)) = u • m.Ub ps
  | [] => by simp [usedL, Ub]
  | p :: ps => by
    have ih := usedL_sd u ps
    simp only [usedL, Ub, List.map_cons, List.sum_cons] at *
    rw [ih, smul_add]
    congr 1
    simp [SD.used, sd, rcv, smul_add, Finsupp.smul_single, mul_comm]

theorem madeL_sd (u : ℕ) : ∀ ps : List MPair,
    (∀ p ∈ ps, m.v0 + (m.comp p.c').s - p.j + 1 * (m.v0 + (m.comp p.c).s - p.i) = m.h - p.j) →
    madeL (ps.map (m.sd u)) = u • m.Mb ps
  | [], _ => by simp [madeL, Mb]
  | p :: ps, hp => by
    have ih := madeL_sd u ps (fun q hq => hp q (by simp [hq]))
    simp only [madeL, Mb, List.map_cons, List.sum_cons] at *
    rw [ih, smul_add]
    congr 1
    have := hp p (by simp)
    simp only [SD.made, sd, mv] at *
    rw [this]
    simp [Finsupp.smul_single, mul_comm]

end MixCert

/-! ### Generic list lemmas -/

theorem sum_filter_succ {α : Type} (lam : α → ℕ) (f : α → Pop) (L : ℕ) : ∀ ps : List α,
    ((ps.filter fun p => lam p ≤ L + 1).map f).sum
      = ((ps.filter fun p => lam p ≤ L).map f).sum + ((ps.filter fun p => lam p = L + 1).map f).sum
  | [] => by simp
  | p :: ps => by
    have ih := sum_filter_succ lam f L ps
    simp only [List.filter_cons]
    split_ifs with a b c <;> simp only [decide_eq_true_eq] at * <;>
      first
        | omega
        | (simp only [List.map_cons, List.sum_cons, ih]; abel)

theorem sum_filter_le {α : Type} (q : α → Bool) (f : α → Pop) : ∀ ps : List α,
    ((ps.filter q).map f).sum ≤ (ps.map f).sum
  | [] => by simp
  | p :: ps => by
    have ih := sum_filter_le q f ps
    by_cases h : q p = true
    · simp only [List.filter_cons, h, if_true, List.map_cons, List.sum_cons]
      exact add_le_add le_rfl ih
    · simp only [List.filter_cons, h, List.map_cons, List.sum_cons]
      exact le_trans ih le_add_self

theorem list_sum_getD {α : Type} (d : α) (g : α → Pop) : ∀ l : List α,
    (l.map g).sum = ∑ c ∈ Finset.range l.length, g (l.getD c d)
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, list_sum_getD d g l]
    simp [add_comm]

namespace MixCert

variable (m : MixCert)

/-- The state population of a component, scaled: `g cp = t • 2^(l - l_c) • statePop (v0 + s) n`. -/
noncomputable def gpop (cp : Comp) : Pop := cp.t • 2 ^ (m.l - cp.l) • statePop (m.v0 + cp.s) cp.n

/-- `Y_(c,k) = t_c 2^(l - l_c) n^c_k`. -/
def Y (c k : ℕ) : ℕ := (m.comp c).t * 2 ^ (m.l - (m.comp c).l) * (m.comp c).n.get k

theorem gpop_eq (c : ℕ) :
    m.gpop (m.comp c) = ∑ k ∈ Finset.range 4, Finsupp.single (m.v0 + (m.comp c).s - k, k) (m.Y c k) := by
  simp only [gpop, statePop, toPop, stateAL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Y, V4.get, smul_add,
    Finsupp.smul_single, smul_eq_mul, Nat.sub_zero, mul_assoc]
  abel

/-- The labelled population: objects labelled by (component, kind). -/
noncomputable def YL : (ℕ × ℕ) →₀ ℕ :=
  ∑ q ∈ Finset.range m.comps.length ×ˢ Finset.range 4, Finsupp.single q (m.Y q.1 q.2)

noncomputable def UL (ps : List MPair) : (ℕ × ℕ) →₀ ℕ :=
  (ps.map fun p => Finsupp.single (p.c', p.j) p.x + Finsupp.single (p.c, p.i) p.x).sum

/-- From labels to types. -/
def tau (q : ℕ × ℕ) : ℕ × ℕ := (m.v0 + (m.comp q.1).s - q.2, q.2)

theorem YL_apply (c k : ℕ) : m.YL (c, k) = if c < m.comps.length ∧ k < 4 then m.Y c k else 0 := by
  simp only [YL, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp

theorem UL_apply (c k : ℕ) : ∀ ps : List MPair, UL ps (c, k)
    = ((ps.filter fun p => p.c' = c ∧ p.j = k).map MPair.x).sum
      + ((ps.filter fun p => p.c = c ∧ p.i = k).map MPair.x).sum
  | [] => by simp [UL]
  | p :: ps => by
    have ih := UL_apply c k ps
    simp only [UL, List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq,
      List.filter_cons] at *
    rw [ih]
    by_cases h1 : p.c' = c ∧ p.j = k <;> by_cases h2 : p.c = c ∧ p.i = k <;> simp [h1, h2] <;> omega

theorem mapDomain_UL : ∀ ps : List MPair, Finsupp.mapDomain m.tau (UL ps) = m.Ub ps
  | [] => by simp [UL, Ub]
  | p :: ps => by
    have ih := mapDomain_UL ps
    simp only [UL, Ub, List.map_cons, List.sum_cons, Finsupp.mapDomain_add, Finsupp.mapDomain_single] at *
    rw [ih]; rfl

theorem mapDomain_YL : Finsupp.mapDomain m.tau m.YL = (m.comps.map m.gpop).sum := by
  rw [list_sum_getD ⟨0, 0, ⟨0, 0, 0, 0⟩, 0⟩ m.gpop m.comps, YL, Finsupp.mapDomain_finsetSum,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := m.gpop_eq c
  simp only [comp] at this
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.mapDomain_single]; rfl

/-- Condition 4 (every object is used exactly once), in terms of populations. -/
theorem Valid.Ub_eq (hv : m.Valid) : m.Ub m.pairs = (m.comps.map m.gpop).sum := by
  rw [← mapDomain_YL, ← mapDomain_UL]
  congr 1
  ext ⟨c, k⟩
  rw [UL_apply, YL_apply]
  by_cases h : c < m.comps.length ∧ k < 4
  · rw [if_pos h, add_comm]; exact hv.used c h.1 k h.2
  · rw [if_neg h]
    have e1 : (m.pairs.filter fun p => p.c' = c ∧ p.j = k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have := hv.pair p hp
      simp only [decide_eq_true_eq]
      rintro ⟨rfl, rfl⟩
      exact h ⟨this.2.1, by omega⟩
    have e2 : (m.pairs.filter fun p => p.c = c ∧ p.i = k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have := hv.pair p hp
      simp only [decide_eq_true_eq]
      rintro ⟨rfl, rfl⟩
      exact h ⟨this.1, by omega⟩
    rw [e1, e2]; simp

theorem Mb_eq : ∀ ps : List MPair, (∀ p ∈ ps, p.j ≤ 3) →
    m.Mb ps = toPop (stateAL m.h ⟨((ps.filter fun p => p.j = 0).map MPair.x).sum,
      ((ps.filter fun p => p.j = 1).map MPair.x).sum, ((ps.filter fun p => p.j = 2).map MPair.x).sum,
      ((ps.filter fun p => p.j = 3).map MPair.x).sum⟩)
  | [], _ => by simp [Mb, toPop, stateAL]
  | p :: ps, hp => by
    have ih := Mb_eq ps (fun q hq => hp q (by simp [hq]))
    have hj := hp p (by simp)
    obtain ⟨c, i, c', j, x⟩ := p
    simp only at hj
    simp only [Mb, List.map_cons, List.sum_cons] at *
    rw [ih]
    interval_cases j <;>
      simp [toPop, stateAL, List.filter_cons, Finsupp.single_add] <;> abel

end MixCert

/-- **Lemma M (Mix Lemma).** A valid mix certificate whose components are states yields the state
`(h, top, F * 2^(top - L0))`. -/
theorem mix_lemma (m : MixCert) (hv : m.Valid) (hst : ∀ cp ∈ m.comps, IsState (m.v0 + cp.s) cp.l cp.n) :
    IsState m.h m.top m.out := by
  -- facts about components and pairs
  have hcomp : ∀ c < m.comps.length, m.comp c ∈ m.comps := by
    intro c hc
    simp only [MixCert.comp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    exact List.getElem_mem hc
  have hpair : ∀ p ∈ m.pairs, 4 ≤ m.v0 + (m.comp p.c).s ∧ 4 ≤ m.v0 + (m.comp p.c').s := by
    intro p hp
    have := hv.pair p hp
    exact ⟨(hst _ (hcomp _ this.1)).1, (hst _ (hcomp _ this.2.1)).1⟩
  have hmade : ∀ p ∈ m.pairs,
      m.v0 + (m.comp p.c').s - p.j + 1 * (m.v0 + (m.comp p.c).s - p.i) = m.h - p.j := by
    intro p hp
    have h1 := hv.pair p hp
    have h2 := hpair p hp
    have h3 := hv.h_eq
    omega
  have hlegal : ∀ p ∈ m.pairs, (m.mv p).1 + (m.mv p).2 + p.j = 2 * m.lam p := by
    intro p hp
    have h1 := hv.pair p hp
    simp only [MixCert.mv, MixCert.lam]
    omega
  -- the base population at level L0 = l + N
  have hl3 : 3 ≤ m.l := by
    have hne : m.comps ≠ [] := by
      intro h0
      have := hv.tsum
      rw [h0] at this
      exact absurd this.symm (by positivity)
    obtain ⟨cp, hcp⟩ := List.exists_mem_of_ne_nil _ hne
    have := (hst cp hcp).2.1
    have := hv.lev cp hcp
    omega
  have hbase : St 3 (m.l + m.N) (m.comps.map m.gpop).sum := by
    have := St.mix hl3 m.N (m.comps.map fun cp => (cp.t, 2 ^ (m.l - cp.l) • statePop (m.v0 + cp.s) cp.n)) ?_ ?_
    · have e : m.gpop = fun cp => cp.t • 2 ^ (m.l - cp.l) • statePop (m.v0 + cp.s) cp.n := rfl
      rw [e]
      simpa [wsum, Function.comp_def] using this
    · intro w hw
      obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hw
      have h1 := hst cp hcp
      have := St.lift h1.2.1 h1.2.2 (m.l - cp.l)
      rwa [show cp.l + (m.l - cp.l) = m.l by have := hv.lev cp hcp; omega] at this
    · rw [List.map_map]
      exact hv.tsum
  have hUb := hv.Ub_eq
  -- induction over the levels
  have hinv : ∀ n : ℕ, m.l + m.N + n ≤ m.top →
      St 3 (m.l + m.N + n) (2 ^ n • ((m.comps.map m.gpop).sum
        - m.Ub (m.pairs.filter fun p => m.lam p ≤ m.l + m.N + n)
        + m.Mb (m.pairs.filter fun p => m.lam p ≤ m.l + m.N + n))) := by
    intro n
    induction n with
    | zero =>
      intro _
      have e : (m.pairs.filter fun p => m.lam p ≤ m.l + m.N + 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        have := (hv.pair p hp).2.2.2.2.2.2.1
        simp only [decide_eq_true_eq]
        omega
      rw [e]
      simpa [MixCert.Ub, MixCert.Mb] using hbase
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      set L := m.l + m.N + n with hL
      set P0 := (m.comps.map m.gpop).sum with hP0
      have hsplitU := sum_filter_succ m.lam (fun p => Finsupp.single (m.rcv p) p.x + Finsupp.single (m.mv p) p.x)
        L m.pairs
      have hsplitM := sum_filter_succ m.lam (fun p => Finsupp.single (m.h - p.j, p.j) p.x) L m.pairs
      have hleU := sum_filter_le (fun p => decide (m.lam p ≤ L + 1))
        (fun p => Finsupp.single (m.rcv p) p.x + Finsupp.single (m.mv p) p.x) m.pairs
      change m.Ub (m.pairs.filter fun p => m.lam p ≤ L + 1)
        = m.Ub (m.pairs.filter fun p => m.lam p ≤ L) + m.Ub (m.pairs.filter fun p => m.lam p = L + 1) at hsplitU
      change m.Mb (m.pairs.filter fun p => m.lam p ≤ L + 1)
        = m.Mb (m.pairs.filter fun p => m.lam p ≤ L) + m.Mb (m.pairs.filter fun p => m.lam p = L + 1) at hsplitM
      change m.Ub (m.pairs.filter fun p => m.lam p ≤ L + 1) ≤ m.Ub m.pairs at hleU
      rw [hUb, hsplitU] at hleU
      have hmem : ∀ p ∈ m.pairs.filter (fun p => m.lam p = L + 1), p ∈ m.pairs ∧ m.lam p = L + 1 := by
        intro p hp
        simpa using List.mem_filter.mp hp
      have hsteps := St.steps (by omega : 3 ≤ L) ih'
        ((m.pairs.filter fun p => m.lam p = L + 1).map (m.sd (2 ^ n))) ?_ ?_
      · rw [m.usedL_sd, m.madeL_sd _ _ (fun p hp => hmade p (hmem p hp).1)] at hsteps
        have e : (2 : ℕ) • (2 ^ n • (P0 - m.Ub (m.pairs.filter fun p => m.lam p ≤ L)
              + m.Mb (m.pairs.filter fun p => m.lam p ≤ L))
              - 2 ^ n • m.Ub (m.pairs.filter fun p => m.lam p = L + 1)
              + 2 ^ n • m.Mb (m.pairs.filter fun p => m.lam p = L + 1))
            = 2 ^ (n + 1) • (P0 - m.Ub (m.pairs.filter fun p => m.lam p ≤ L + 1)
              + m.Mb (m.pairs.filter fun p => m.lam p ≤ L + 1)) := by
          rw [hsplitU, hsplitM]
          ext t
          have hle := hleU t
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul] at hle ⊢
          obtain ⟨Z, hZ⟩ : ∃ Z, P0 t - m.Ub (m.pairs.filter fun p => m.lam p ≤ L) t
              + m.Mb (m.pairs.filter fun p => m.lam p ≤ L) t
              = Z + m.Ub (m.pairs.filter fun p => m.lam p = L + 1) t :=
            ⟨P0 t - m.Ub (m.pairs.filter fun p => m.lam p ≤ L) t
              + m.Mb (m.pairs.filter fun p => m.lam p ≤ L) t
              - m.Ub (m.pairs.filter fun p => m.lam p = L + 1) t, by omega⟩
          have e2 : P0 t - (m.Ub (m.pairs.filter fun p => m.lam p ≤ L) t
              + m.Ub (m.pairs.filter fun p => m.lam p = L + 1) t)
              + (m.Mb (m.pairs.filter fun p => m.lam p ≤ L) t
                + m.Mb (m.pairs.filter fun p => m.lam p = L + 1) t)
              = Z + m.Mb (m.pairs.filter fun p => m.lam p = L + 1) t := by omega
          rw [hZ, e2, Nat.mul_add (2 ^ n) Z, Nat.add_sub_cancel, pow_succ]
          ring
        rw [e] at hsteps
        rwa [show L + 1 = m.l + m.N + (n + 1) by omega] at hsteps
      · intro s hs
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
        have := hmem p hp
        have h2 := hlegal p this.1
        simp only [MixCert.sd]
        rw [h2, this.2]
      · rw [m.usedL_sd]
        intro t
        have hle := hleU t
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul] at hle ⊢
        exact Nat.mul_le_mul_left _ (by omega)
  -- the last level
  have hfin := hinv (m.top - (m.l + m.N)) (by have := hv.top_ge; omega)
  have e1 : (m.pairs.filter fun p => m.lam p ≤ m.l + m.N + (m.top - (m.l + m.N))) = m.pairs := by
    rw [List.filter_eq_self]
    intro p hp
    have := (hv.pair p hp).2.2.2.2.2.2.2.1
    have := hv.top_ge
    simp only [decide_eq_true_eq]
    omega
  rw [e1, hUb, tsub_self, zero_add, show m.l + m.N + (m.top - (m.l + m.N)) = m.top by have := hv.top_ge; omega,
    m.Mb_eq m.pairs (fun p hp => (hv.pair p hp).2.2.2.1), ← toPop_scale] at hfin
  exact ⟨hv.h4, by have := hv.top_ge; omega, hfin⟩

/-- The checker for the arithmetical conditions of a mix certificate with claimed output `n`. -/
def mixOK (m : MixCert) (n : V4) : Bool :=
  m.h == 2 * m.v0 + m.d && decide (4 ≤ m.h) && decide (m.l + m.N ≤ m.top) && decide (m.top ≤ m.h) &&
  (m.comps.map Comp.t).sum == 2 ^ m.N && (m.comps.all fun cp => decide (cp.l ≤ m.l)) &&
  (m.pairs.all fun p => decide (p.c < m.comps.length ∧ p.c' < m.comps.length ∧ p.i ≤ 3 ∧ p.j ≤ 3 ∧
    p.i + m.d = (m.comp p.c).s + (m.comp p.c').s ∧ (m.v0 + (m.comp p.c).s + p.j) % 2 = 0 ∧
    m.l + m.N + 1 ≤ m.lam p ∧ m.lam p ≤ m.top ∧ p.i < m.v0 + (m.comp p.c).s)) &&
  ((List.range m.comps.length).all fun c => (List.range 4).all fun k =>
    ((m.pairs.filter fun p => p.c = c ∧ p.i = k).map MPair.x).sum +
      ((m.pairs.filter fun p => p.c' = c ∧ p.j = k).map MPair.x).sum
      == (m.comp c).t * 2 ^ (m.l - (m.comp c).l) * (m.comp c).n.get k) &&
  decide (m.out = n)

theorem mixOK_sound {m : MixCert} {n : V4} (h : mixOK m n = true) : m.Valid ∧ m.out = n := by
  simp only [mixOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩

/-- Lemma M for a checked certificate. -/
theorem mix_sound (m : MixCert) (n : V4) (hst : ∀ cp ∈ m.comps, IsState (m.v0 + cp.s) cp.l cp.n)
    (hc : mixOK m n = true) : IsState m.h m.top n := by
  obtain ⟨hv, rfl⟩ := mixOK_sound hc
  exact mix_lemma m hv hst

theorem allNil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp

theorem allCons {α : Type} {P : α → Prop} {a : α} {l : List α} (h1 : P a) (h2 : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1
  · exact h2 x hx

end Cup
