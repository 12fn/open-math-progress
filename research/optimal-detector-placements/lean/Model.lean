import Mathlib

/-!
Refutation of Conjecture 5.1 of W. A. Malik, N. C. Martins and A. Swami, "Optimal Sensor Placement for
Intruder Detection", arXiv:1109.5466, for `M = 9` detectors and every number `N ≥ 9` of sites.
-/

open Finset

namespace DetectorPlacement

/-- `p_i(y)`: probability of the readings `y` when the source is at site `i`; detector `k` stands at site `u k`,
fires with probability `d` (`P_D`) at the source's site and with probability `f` (`P_F`) elsewhere. -/
noncomputable def prob {M N : ℕ} (f d : ℝ) (u : Fin M → Fin N) (i : Fin N) (y : Fin M → Bool) : ℝ :=
  ∏ k, if u k = i then (if y k then d else 1 - d) else (if y k then f else 1 - f)

/-- Probability of error of the decision rule `δ`, the source being uniform on the `N` sites. -/
noncomputable def errorProb {M N : ℕ} (f d : ℝ) (u : Fin M → Fin N) (δ : (Fin M → Bool) → Fin N) : ℝ :=
  (1 / N) * ∑ i, ∑ y with δ y ≠ i, prob f d u i y

/-- `u`, with a suitable decision rule, attains the least error probability over all placements and rules. -/
def IsOptimal {M N : ℕ} (f d : ℝ) (u : Fin M → Fin N) : Prop :=
  ∃ δ, ∀ u' δ', errorProb f d u δ ≤ errorProb (M := M) (N := N) f d u' δ'

/-- The placement vector `(v_1, …, v_N)` up to order: the numbers of detectors at the `N` sites. -/
def occupancy {M N : ℕ} (u : Fin M → Fin N) : Multiset ℕ :=
  (univ : Finset (Fin N)).val.map fun i => #{k | u k = i}

/-- Sum of the `k` largest entries. -/
def topSum (s : Multiset ℕ) (k : ℕ) : ℕ := ((s.sort (· ≥ ·)).take k).sum

/-- `a` majorizes `b`. -/
def Majorizes (a b : Multiset ℕ) : Prop := a.sum = b.sum ∧ ∀ k, topSum b k ≤ topSum a k

/-- Conjecture 5.1 for `(M, N)`: some set `O` of placement vectors is totally ordered by majorization and
contains an optimal placement for every `0 ≤ P_F < P_D ≤ 1`. -/
def Conjecture51 (M N : ℕ) : Prop :=
  ∃ O : Set (Multiset ℕ), (∀ a ∈ O, ∀ b ∈ O, Majorizes a b ∨ Majorizes b a) ∧
    ∀ f d : ℝ, 0 ≤ f → f < d → d ≤ 1 → ∃ u : Fin M → Fin N, IsOptimal f d u ∧ occupancy u ∈ O

/-! ### Reduction to a sum of maxima -/

/-- `N (1 - P_e)` for the rule `δ`. -/
noncomputable def correct {M N : ℕ} (f d : ℝ) (u : Fin M → Fin N) (δ : (Fin M → Bool) → Fin N) : ℝ :=
  ∑ y, prob f d u (δ y) y

lemma sum_prob {M N : ℕ} (f d : ℝ) (u : Fin M → Fin N) (i : Fin N) : ∑ y, prob f d u i y = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun k (b : Bool) => if u k = i then (if b then d else 1 - d) else (if b then f else 1 - f))]
  apply Finset.prod_eq_one
  intro k _
  by_cases h : u k = i <;> simp [h]

lemma errorProb_eq {M N : ℕ} (hN : 0 < N) (f d : ℝ) (u : Fin M → Fin N) (δ : (Fin M → Bool) → Fin N) :
    errorProb f d u δ = 1 - correct f d u δ / N := by
  have h : ∑ i, ∑ y with δ y ≠ i, prob f d u i y = N - correct f d u δ := by
    have h1 : ∀ i, ∑ y with δ y ≠ i, prob f d u i y
        = 1 - ∑ y, if δ y = i then prob f d u i y else 0 := by
      intro i
      rw [← sum_prob f d u i, ← Finset.sum_sub_distrib, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : δ y = i <;> simp [h]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp [correct]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [errorProb, h]
  field_simp

lemma optimal_iff {M N : ℕ} (hN : 0 < N) {f d : ℝ} {u : Fin M → Fin N} (h : IsOptimal f d u) :
    ∃ δ, ∀ u' δ', correct (M := M) (N := N) f d u' δ' ≤ correct f d u δ := by
  obtain ⟨δ, h⟩ := h
  refine ⟨δ, fun u' δ' => ?_⟩
  have := h u' δ'
  rw [errorProb_eq hN, errorProb_eq hN] at this
  have hN' : (0 : ℝ) < N := by positivity
  have h2 : correct f d u' δ' / N ≤ correct f d u δ / N := by linarith
  exact (div_le_div_iff_of_pos_right hN').1 h2

/-! ### An integer evaluation by recursion on the detectors -/

/-- multiply entry `s` by `c` and all others by `h` -/
def upd (c h : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, x :: xs => x * c :: xs.map (· * h)
  | s + 1, x :: xs => x * h :: upd c h s xs

def lmax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (lmax xs)

/-- `val a a' b b' sites acc`: sum over all readings of the largest entry; `a, a'` are the integer weights of
an alarm and of silence away from the source, `b, b'` those at the source. -/
def val (a a' b b' : ℕ) : List ℕ → List ℕ → ℕ
  | [], acc => lmax acc
  | s :: ss, acc => val a a' b b' ss (upd b a s acc) + val a a' b b' ss (upd b' a' s acc)

/-- integer version of `prob` with an initial factor -/
def iprob (a a' b b' : ℕ) {m : ℕ} (u : Fin m → ℕ) (y : Fin m → Bool) (i : ℕ) : ℕ :=
  ∏ k, if u k = i then (if y k then b else b') else (if y k then a else a')

lemma getElem?_upd (c h : ℕ) (s : ℕ) (l : List ℕ) (i : ℕ) :
    (upd c h s l)[i]? = (l[i]?).map (fun x => x * if s = i then c else h) := by
  induction l generalizing s i with
  | nil => simp [upd]
  | cons x xs ih =>
    cases s with
    | zero =>
      cases i with
      | zero => simp [upd]
      | succ i => simp [upd]
    | succ s =>
      cases i with
      | zero => simp [upd]
      | succ i => simp [upd, ih]

lemma le_lmax {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ lmax l := by
  induction l with
  | nil => simp at h
  | cons z zs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma lmax_mem {l : List ℕ} (h : l ≠ []) : lmax l ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons z zs ih =>
    by_cases hz : zs = []
    · subst hz; simp [lmax]
    · rcases le_total z (lmax zs) with h1 | h1
      · rw [lmax, max_eq_right h1]; exact List.mem_cons_of_mem _ (ih hz)
      · rw [lmax, max_eq_left h1]; exact List.mem_cons_self

lemma length_upd (c h s : ℕ) (l : List ℕ) : (upd c h s l).length = l.length := by
  induction l generalizing s with
  | nil => simp [upd]
  | cons x xs ih => cases s <;> simp [upd, ih]

lemma sum_bool_cons {m : ℕ} (F : (Fin (m + 1) → Bool) → ℕ) :
    ∑ y, F y = (∑ y : Fin m → Bool, F (Fin.cons true y)) + ∑ y : Fin m → Bool, F (Fin.cons false y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

/-- `val` is the sum over readings of the largest entry `acc_i * iprob_i`. -/
lemma val_eq (a a' b b' : ℕ) {m : ℕ} (u : Fin m → ℕ) (acc : List ℕ) :
    val a a' b b' (List.ofFn u) acc
      = ∑ y : Fin m → Bool, lmax (acc.mapIdx fun i x => x * iprob a a' b b' u y i) := by
  induction m generalizing acc with
  | zero =>
    have : ∀ y : Fin 0 → Bool, (acc.mapIdx fun i x => x * iprob a a' b b' u y i) = acc := by
      intro y
      apply List.ext_getElem?
      intro i
      simp [iprob]
    simp only [this]
    simp [val]
  | succ m ih =>
    rw [List.ofFn_succ, val, ih, ih, sum_bool_cons]
    congr 1 <;>
    · apply Finset.sum_congr rfl
      intro y _
      congr 1
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_mapIdx, getElem?_upd, iprob, Fin.prod_univ_succ, Option.map_map]
      congr 1
      funext x
      simp [Function.comp, mul_assoc]

/-! ### Every placement is a relabelling of one of 30 representatives -/

def reps : List (Fin 9 → Fin 9) :=
  [![0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 1],
   ![0, 0, 0, 0, 0, 0, 0, 1, 1],
   ![0, 0, 0, 0, 0, 0, 0, 1, 2],
   ![0, 0, 0, 0, 0, 0, 1, 1, 1],
   ![0, 0, 0, 0, 0, 0, 1, 1, 2],
   ![0, 0, 0, 0, 0, 0, 1, 2, 3],
   ![0, 0, 0, 0, 0, 1, 1, 1, 1],
   ![0, 0, 0, 0, 0, 1, 1, 1, 2],
   ![0, 0, 0, 0, 0, 1, 1, 2, 2],
   ![0, 0, 0, 0, 0, 1, 1, 2, 3],
   ![0, 0, 0, 0, 0, 1, 2, 3, 4],
   ![0, 0, 0, 0, 1, 1, 1, 1, 2],
   ![0, 0, 0, 0, 1, 1, 1, 2, 2],
   ![0, 0, 0, 0, 1, 1, 1, 2, 3],
   ![0, 0, 0, 0, 1, 1, 2, 2, 3],
   ![0, 0, 0, 0, 1, 1, 2, 3, 4],
   ![0, 0, 0, 0, 1, 2, 3, 4, 5],
   ![0, 0, 0, 1, 1, 1, 2, 2, 2],
   ![0, 0, 0, 1, 1, 1, 2, 2, 3],
   ![0, 0, 0, 1, 1, 1, 2, 3, 4],
   ![0, 0, 0, 1, 1, 2, 2, 3, 3],
   ![0, 0, 0, 1, 1, 2, 2, 3, 4],
   ![0, 0, 0, 1, 1, 2, 3, 4, 5],
   ![0, 0, 0, 1, 2, 3, 4, 5, 6],
   ![0, 0, 1, 1, 2, 2, 3, 3, 4],
   ![0, 0, 1, 1, 2, 2, 3, 4, 5],
   ![0, 0, 1, 1, 2, 3, 4, 5, 6],
   ![0, 0, 1, 2, 3, 4, 5, 6, 7],
   ![0, 1, 2, 3, 4, 5, 6, 7, 8]]

def nz (s : Multiset ℕ) : Multiset ℕ := s.filter (· ≠ 0)

/-- the nonincreasing lists of numbers in `[1, m]` with sum `n` and at most `c` entries -/
def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | c + 1, n, m => if n = 0 then [[]] else
      (List.range m).flatMap fun k => if k + 1 ≤ n then (gen c (n - (k + 1)) (k + 1)).map ((k + 1) :: ·) else []

lemma mem_gen (c n m : ℕ) (l : List ℕ) (hs : l.Pairwise (· ≥ ·)) (hm : ∀ x ∈ l, 1 ≤ x ∧ x ≤ m)
    (hn : l.sum = n) (hc : l.length ≤ c) : l ∈ gen c n m := by
  induction c generalizing n m l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hc)
    subst this; simp at hn; simp [gen, ← hn]
  | succ c ih =>
    cases l with
    | nil => simp at hn; simp [gen, ← hn]
    | cons x xs =>
      have hx := hm x (by simp)
      rw [List.sum_cons] at hn
      have hn0 : n ≠ 0 := by omega
      rw [gen, if_neg hn0, List.mem_flatMap]
      refine ⟨x - 1, by rw [List.mem_range]; omega, ?_⟩
      have e : x - 1 + 1 = x := by omega
      rw [e, if_pos (by omega)]
      rw [List.pairwise_cons] at hs
      refine List.mem_map.2 ⟨xs, ih _ _ _ hs.2 ?_ (by omega) (by simpa using hc), rfl⟩
      intro y hy
      exact ⟨(hm y (by simp [hy])).1, hs.1 y hy⟩

lemma gen_reps : ∀ l ∈ gen 9 9 9, ∃ g ∈ reps, nz (occupancy g) = (l : Multiset ℕ) := by
  decide +kernel

lemma length_le_sum (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [List.length_cons, List.sum_cons]; omega

lemma reps_complete (s : Multiset ℕ) (h9 : s.sum = 9) : ∃ g ∈ reps, nz (occupancy g) = nz s := by
  have hsum : (nz s).sum = 9 := by
    have h1 := congrArg Multiset.sum (Multiset.filter_add_not (fun x => x ≠ 0) s)
    rw [Multiset.sum_add, h9] at h1
    have h2 : (s.filter (fun x => ¬ x ≠ 0)).sum = 0 :=
      Multiset.sum_eq_zero fun x hx => by simpa using (Multiset.mem_filter.1 hx).2
    rw [h2] at h1
    exact h1
  have hl : ((nz s).sort (· ≥ ·) : Multiset ℕ) = nz s := Multiset.sort_eq _ _
  have hpos : ∀ x ∈ (nz s).sort (· ≥ ·), 1 ≤ x := by
    intro x hx
    have := (Multiset.mem_filter.1 ((Multiset.mem_sort _).1 hx)).2
    omega
  have hs9 : ((nz s).sort (· ≥ ·)).sum = 9 := by
    rw [← Multiset.sum_coe, hl, hsum]
  obtain ⟨g, hg, h⟩ := gen_reps ((nz s).sort (· ≥ ·)) (mem_gen 9 9 9 _ (Multiset.pairwise_sort _ _)
    (fun x hx => ⟨hpos x hx, (List.single_le_sum (by simp) x hx).trans hs9.le⟩) hs9
    ((length_le_sum _ hpos).trans hs9.le))
  exact ⟨g, hg, h.trans hl⟩

lemma eq_of_nz {s t : Multiset ℕ} (hc : Multiset.card s = Multiset.card t) (h : nz s = nz t) : s = t := by
  have key : ∀ r : Multiset ℕ, r = nz r + Multiset.replicate (Multiset.card r - Multiset.card (nz r)) 0 := by
    intro r
    have h1 := Multiset.filter_add_not (fun x => x ≠ 0) r
    have h2 : r.filter (fun x => ¬ x ≠ 0) = Multiset.replicate (Multiset.card (r.filter (fun x => ¬ x ≠ 0))) 0 := by
      rw [Multiset.eq_replicate]
      exact ⟨rfl, fun b hb => by simpa using (Multiset.mem_filter.1 hb).2⟩
    have h3 := congrArg Multiset.card h1
    rw [Multiset.card_add] at h3
    have h4 : Multiset.card (r.filter (fun x => ¬ x ≠ 0)) = Multiset.card r - Multiset.card (nz r) := by
      unfold nz; omega
    rw [h4] at h2
    rw [h2] at h1
    exact h1.symm
  rw [key s, key t, h, hc]

lemma occupancy_sum {M N : ℕ} (u : Fin M → Fin N) : (occupancy u).sum = M := by
  have := Finset.card_eq_sum_card_fiberwise (f := u) (s := univ) (t := univ) (fun _ _ => by simp)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

lemma card_occupancy {M N : ℕ} (u : Fin M → Fin N) : Multiset.card (occupancy u) = N := by
  simp [occupancy]

/-- a representative, placed on `N ≥ 9` sites -/
def lift {N : ℕ} (hN : 9 ≤ N) (g : Fin 9 → Fin 9) : Fin 9 → Fin N := fun k => Fin.castLE hN (g k)

lemma nz_occupancy_lift {N : ℕ} (hN : 9 ≤ N) (g : Fin 9 → Fin 9) :
    nz (occupancy (lift hN g)) = nz (occupancy g) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h1 : ∀ i : Fin 9, #{k | lift hN g k = Fin.castAdd r i} = #{k | g k = i} := by
    intro i
    congr 1; ext k
    simp [lift, Fin.ext_iff]
  have h2 : ∀ i : Fin r, #{k | lift hN g k = Fin.natAdd 9 i} = 0 := by
    intro i
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ h
    have := congrArg Fin.val h
    simp [lift] at this
    omega
  have h3 : ((univ : Finset (Fin (9 + r))).val.map fun i => #{k | lift hN g k = i})
      = ((univ : Finset (Fin 9)).val.map fun i => #{k | g k = i}) + (univ : Finset (Fin r)).val.map fun _ => 0 := by
    have : (univ : Finset (Fin (9 + r))).val
        = (univ : Finset (Fin 9)).val.map (Fin.castAdd r) + (univ : Finset (Fin r)).val.map (Fin.natAdd 9) := by
      rw [← Multiset.map_univ_val_equiv finSumFinEquiv]
      rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map,
        Multiset.map_map]
      rfl
    rw [this, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1
    · exact Multiset.map_congr rfl fun i _ => h1 i
    · exact Multiset.map_congr rfl fun i _ => h2 i
  unfold nz occupancy
  rw [h3, Multiset.filter_add]
  simp only [add_eq_left]
  rw [Multiset.filter_eq_nil]
  intro a ha
  simpa using (Multiset.mem_map.1 ha).elim fun _ h => h.2.symm

lemma exists_equiv {α β : Type} [Fintype α] [Fintype β] {γ : Type} [DecidableEq γ] (f : α → γ) (g : β → γ)
    (h : ∀ c, #{a | f a = c} = #{b | g b = c}) : ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  have : ∀ c, Nonempty ({a // f a = c} ≃ {b // g b = c}) := fun c =>
    ⟨Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h c)⟩
  let E := fun c => (this c).some
  exact ⟨Equiv.ofFiberEquiv E, fun a => Equiv.ofFiberEquiv_map E a⟩

lemma exists_relabel {M N : ℕ} (u w : Fin M → Fin N) (h : occupancy u = occupancy w) :
    ∃ (σ : Fin N ≃ Fin N) (e : Fin M ≃ Fin M), ∀ k, w (e k) = σ (u k) := by
  obtain ⟨σ, hσ⟩ := exists_equiv (fun i : Fin N => #{k | u k = i}) (fun i : Fin N => #{k | w k = i}) (by
    intro c
    have := congrArg (Multiset.count c) h
    simp only [occupancy, Multiset.count_map] at this
    simpa [Finset.card_def, eq_comm] using this)
  obtain ⟨e, he⟩ := exists_equiv (fun k => σ (u k)) w (by
    intro c
    have := hσ (σ.symm c)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]
    congr 1; ext k
    simp [Equiv.eq_symm_apply])
  exact ⟨σ, e, he⟩

lemma exists_rep {N : ℕ} (hN : 9 ≤ N) (u : Fin 9 → Fin N) :
    ∃ g ∈ reps, occupancy u = occupancy (lift hN g) := by
  obtain ⟨g, hg, h⟩ := reps_complete (occupancy u) (occupancy_sum u)
  refine ⟨g, hg, eq_of_nz (by rw [card_occupancy, card_occupancy]) ?_⟩
  rw [nz_occupancy_lift, h]

/-! ### Values of the representatives -/

/-- integer value of a representative: ten sites are followed, the tenth one being always empty -/
def ival (a a' b b' : ℕ) (g : Fin 9 → Fin 9) : ℕ :=
  val a a' b b' (List.ofFn fun k => (g k : ℕ)) (List.replicate 10 1)

lemma prob_lift {N : ℕ} (hN : 9 ≤ N) (a a' b b' : ℕ) (ha : a + a' = 24) (hb : b + b' = 24)
    (g : Fin 9 → Fin 9) (j : Fin N) (y : Fin 9 → Bool) :
    prob (a / 24) (b / 24) (lift hN g) j y * 24 ^ 9
      = (iprob a a' b b' (fun k => (g k : ℕ)) y (min j 9) : ℕ) := by
  have ha' : (1 : ℝ) - a / 24 = a' / 24 := by
    have : (a : ℝ) + a' = 24 := by exact_mod_cast ha
    linarith
  have hb' : (1 : ℝ) - b / 24 = b' / 24 := by
    have : (b : ℝ) + b' = 24 := by exact_mod_cast hb
    linarith
  have h24 : (24 : ℝ) ^ 9 = ∏ _k : Fin 9, (24 : ℝ) := by simp
  unfold prob iprob
  rw [h24, ← Finset.prod_mul_distrib, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro k _
  have hk : (lift hN g k = j) ↔ ((g k : ℕ) = min (j : ℕ) 9) := by
    have := (g k).isLt
    simp only [lift, Fin.ext_iff, Fin.val_castLE]
    omega
  rw [ha', hb']
  by_cases h : lift hN g k = j
  · rw [if_pos h, if_pos (hk.1 h)]
    cases y k <;> simp
  · rw [if_neg h, if_neg (fun h' => h (hk.2 h'))]
    cases y k <;> simp

lemma ival_eq (a a' b b' : ℕ) (g : Fin 9 → Fin 9) :
    ival a a' b b' g = ∑ y : Fin 9 → Bool,
      lmax ((List.replicate 10 1).mapIdx fun i x => x * iprob a a' b b' (fun k => (g k : ℕ)) y i) :=
  val_eq ..

/-- no rule does better with a representative than its integer value says -/
lemma correct_lift_le {N : ℕ} (hN : 9 ≤ N) (a a' b b' : ℕ) (ha : a + a' = 24) (hb : b + b' = 24)
    (g : Fin 9 → Fin 9) (δ : (Fin 9 → Bool) → Fin N) :
    correct (a / 24) (b / 24) (lift hN g) δ * 24 ^ 9 ≤ (ival a a' b b' g : ℕ) := by
  rw [ival_eq, Nat.cast_sum, correct, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  rw [prob_lift hN a a' b b' ha hb, Nat.cast_le]
  apply le_lmax
  rw [List.mem_iff_getElem?]
  refine ⟨min (δ y : ℕ) 9, ?_⟩
  have : min (δ y : ℕ) 9 < 10 := by omega
  simp only [List.getElem?_mapIdx, List.getElem?_replicate, if_pos this, Option.map_some, one_mul]

/-- if site `8` is empty, some rule attains the integer value -/
lemma exists_rule {N : ℕ} (hN : 9 ≤ N) (a a' b b' : ℕ) (ha : a + a' = 24) (hb : b + b' = 24)
    (g : Fin 9 → Fin 9) (hg : ∀ k, (g k : ℕ) ≠ 8) :
    ∃ δ : (Fin 9 → Bool) → Fin N,
      correct (a / 24) (b / 24) (lift hN g) δ * 24 ^ 9 = (ival a a' b b' g : ℕ) := by
  have key : ∀ y : Fin 9 → Bool, ∃ j : Fin N, iprob a a' b b' (fun k => (g k : ℕ)) y (min j 9)
      = lmax ((List.replicate 10 1).mapIdx fun i x => x * iprob a a' b b' (fun k => (g k : ℕ)) y i) := by
    intro y
    have hm := lmax_mem (l := (List.replicate 10 1).mapIdx
      fun i x => x * iprob a a' b b' (fun k => (g k : ℕ)) y i) (by simp)
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hm
    have hi' : i < 10 := by simpa using hi
    rw [← h]
    simp only [List.getElem_mapIdx, List.getElem_replicate, one_mul]
    by_cases h9 : i < 9
    · exact ⟨⟨i, by omega⟩, by simp only; rw [min_eq_left h9.le]⟩
    · have : i = 9 := by omega
      subst this
      refine ⟨⟨8, by omega⟩, ?_⟩
      unfold iprob
      apply Finset.prod_congr rfl
      intro k _
      have h1 := (g k).isLt
      have h2 : ¬ ((g k : ℕ) = min 8 9) := by simpa using hg k
      have h3 : ¬ ((g k : ℕ) = 9) := by omega
      simp only [if_neg h2, if_neg h3]
  choose δ hδ using key
  refine ⟨δ, ?_⟩
  rw [ival_eq, Nat.cast_sum, correct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [prob_lift hN a a' b b' ha hb, hδ]

lemma prob_relabel {M N : ℕ} (f d : ℝ) (u w : Fin M → Fin N) (σ : Fin N ≃ Fin N) (e : Fin M ≃ Fin M)
    (h : ∀ k, w (e k) = σ (u k)) (i : Fin N) (y : Fin M → Bool) :
    prob f d u i y = prob f d w (σ i) (y ∘ e.symm) := by
  unfold prob
  symm
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro k _
  simp [h]

/-- Only the occupancy numbers matter. -/
lemma correct_relabel {M N : ℕ} (f d : ℝ) (u w : Fin M → Fin N) (h : occupancy u = occupancy w)
    (δ : (Fin M → Bool) → Fin N) : ∃ δ', correct f d w δ' = correct f d u δ := by
  obtain ⟨σ, e, he⟩ := exists_relabel u w h
  refine ⟨fun y => σ (δ (y ∘ e)), ?_⟩
  unfold correct
  rw [← (e.arrowCongr (Equiv.refl Bool)).sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  have h1 : (e.arrowCongr (Equiv.refl Bool)) y = y ∘ e.symm := rfl
  have h2 : (y ∘ e.symm) ∘ e = y := by funext k; simp
  simp only [h1, h2]
  exact (prob_relabel f d u w σ e he _ y).symm

/-- If the representative `g₀` has the strictly largest integer value, every optimal placement has its occupancy. -/
lemma optimal_occupancy {N : ℕ} (hN : 9 ≤ N) (a a' b b' : ℕ) (ha : a + a' = 24) (hb : b + b' = 24)
    (g₀ : Fin 9 → Fin 9) (hg₀ : ∀ k, (g₀ k : ℕ) ≠ 8)
    (hbest : ∀ g ∈ reps, ival a a' b b' g₀ ≤ ival a a' b b' g → g = g₀)
    (u : Fin 9 → Fin N) (hu : IsOptimal (a / 24) (b / 24) u) : occupancy u = occupancy (lift hN g₀) := by
  obtain ⟨δ, hδ⟩ := optimal_iff (by omega) hu
  obtain ⟨g, hg, h⟩ := exists_rep hN u
  obtain ⟨δ', hδ'⟩ := correct_relabel (a / 24) (b / 24) u _ h δ
  obtain ⟨δ₀, hδ₀⟩ := exists_rule hN a a' b b' ha hb g₀ hg₀
  have h1 := correct_lift_le hN a a' b b' ha hb g δ'
  have h2 := hδ (lift hN g₀) δ₀
  have h3 : ((ival a a' b b' g₀ : ℕ) : ℝ) ≤ (ival a a' b b' g : ℕ) := by
    rw [← hδ₀]
    refine le_trans ?_ h1
    rw [hδ']
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [h, hbest g hg (by exact_mod_cast h3)]

/-- the placement `(3,2,1,1,1,1)` -/
def gA : Fin 9 → Fin 9 := ![0, 0, 0, 1, 1, 2, 3, 4, 5]
/-- the placement `(2,2,2,2,1)` -/
def gB : Fin 9 → Fin 9 := ![0, 0, 1, 1, 2, 2, 3, 3, 4]

end DetectorPlacement
