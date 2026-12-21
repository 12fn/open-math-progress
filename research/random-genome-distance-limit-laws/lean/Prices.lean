/-! The domination theorem for the dual. We allow arbitrary finite abelian
groups and impose validity on all lists with the target sum. -/
noncomputable section
namespace GenomeLaw
open Finset
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {b : G} {y z : G → ℝ}

def Valid (b : G) (y : G → ℝ) : Prop :=
  (0 ≤ y) ∧ ∀ l : List G, l.sum = b → 1 ≤ (l.map y).sum

def MinValid (b : G) (y : G → ℝ) : Prop :=
  Valid b y ∧ ∀ z, Valid b z → z ≤ y → y ≤ z

lemma exists_minimal [Fintype G] (h : Valid b z) :
    ∃ y ≤ z, MinValid b y := by
  let F := {y : G → ℝ | ∀ l : List G, l.sum = b → 1 ≤ (l.map y).sum}
  have closed : IsClosed F := by
    have cont (l : List G) : Continuous fun p : G → ℝ => (l.map p).sum := by
      induction l with
      | nil => simpa using (continuous_const (X := G → ℝ) (y := (0 : ℝ)))
      | cons a l ih =>
        simpa only [List.map_cons, List.sum_cons, Pi.add_def] using (continuous_apply a).add ih
    unfold F
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le continuous_const (cont l)
  have comp := (isCompact_Icc (a := (0 : G → ℝ)) (b := z)).inter_right closed
  have contSum : Continuous (fun u : G → ℝ => ∑ a, u a) :=
    continuous_finsetSum univ fun i _ => continuous_apply i
  obtain ⟨y,⟨⟨yn,yz⟩,yf⟩,hm⟩ := comp.exists_isMinOn
    ⟨z, ⟨h.1, le_rfl⟩, h.2⟩ contSum.continuousOn
  refine ⟨y, yz, ⟨yn,yf⟩, ?_⟩
  intro u hu uy i
  by_contra! hi
  have hl : ∑ a, u a < ∑ a, y a :=
    sum_lt_sum (fun j _ => uy j) ⟨i, mem_univ i, hi⟩
  exact hl.not_ge (hm (show u ∈ Set.Icc 0 z ∩ F from
    ⟨⟨hu.1,uy.trans yz⟩,hu.2⟩))

-- Any list with sum a can replace every occurrence of a at once.
lemma MinValid.path (h : MinValid b y) (l : List G) :
    y l.sum ≤ (l.map y).sum := by
  classical
  by_contra! hlt
  let p (a : G) := if a = l.sum then (l.map y).sum else y a
  have below : p ≤ y := by
    intro a
    by_cases ha : a = l.sum
    · simpa [p,ha] using hlt.le
    · simp [p,ha]
  have replace (s : List G) :
      ∃ t : List G, t.sum = s.sum ∧ (t.map y).sum = (s.map p).sum := by
    induction s with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons a s ih =>
      obtain ⟨t,ha,hy⟩ := ih
      by_cases e : a = l.sum
      · exact ⟨l ++ t, by simp [e,ha], by simp [p,e,hy]⟩
      · exact ⟨a :: t, by simp [ha], by simp [p,e,hy]⟩
  have ok : Valid b p := by
    constructor
    · intro a
      change 0 ≤ p a
      unfold p
      split
      · apply List.sum_nonneg
        intro t ht
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
        exact h.1.1 i
      · exact h.1.1 a
    · intro s hs
      obtain ⟨t,ha,hy⟩ := replace s
      rw [← hy]
      exact h.1.2 t (ha.trans hs)
  have hy := h.2 p ok below l.sum
  exact hlt.not_ge (by simpa [p] using hy)

lemma MinValid.subadd (h : MinValid b y) (r s : G) :
    y (r+s) ≤ y r + y s := by
  simpa using h.path [r,s]

lemma Valid.pair (h : Valid b y) (r : G) : 1 ≤ y r + y (b-r) := by
  simpa using h.2 [r,b-r] (by simp)

-- For a slack pair with K = y r + y (b-r) > 1, lists using r
-- have cost at least K. Dividing just that price by K preserves validity.
lemma MinValid.slack (h : MinValid b y) (r : G)
    (hk : 1 < y r + y (b-r)) : y r = 0 := by
  classical
  let K := y r + y (b-r)
  have k1 : 1 < K := hk
  have kp : 0 < K := lt_trans zero_lt_one hk
  let p (i : G) := if i = r then y r / K else y i
  have nonneg (i : G) : 0 ≤ y i := h.1.1 i
  have pn (i : G) : 0 ≤ p i := by
    unfold p
    split
    · exact div_nonneg (nonneg r) kp.le
    · exact nonneg i
  have below : p ≤ y := by
    intro i
    by_cases e : i = r
    · simpa [p,e] using (div_le_self (nonneg r) k1.le)
    · simp [p,e]
  have lower (i : G) : y i ≤ K * p i := by
    by_cases e : i = r
    · subst i
      simp only [p, if_true]
      exact (mul_div_cancel₀ (y r) kp.ne').symm.le.trans_eq (by ring)
    · simpa [p,e] using (le_mul_of_one_le_left (nonneg i) k1.le)
  have cost (l : List G) : (l.map y).sum ≤ K * (l.map p).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact add_le_add (lower i) ih
  have ok : Valid b p := by
    refine ⟨pn, ?_⟩
    intro l hl
    by_cases hr : r ∈ l
    · have high : K ≤ (l.map y).sum := by
        obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hr
        have a : (s ++ t).sum = b-r := by
          rw [← hl, List.sum_append, List.sum_append, List.sum_cons]
          abel
        have z := h.path (s ++ t)
        rw [a, List.map_append, List.sum_append] at z
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, K]
        linarith
      exact (mul_le_mul_iff_right₀ kp).mp (by rw [mul_one]; exact high.trans (cost l))
    · have eq : l.map p = l.map y := by
        apply List.map_congr_left
        intro i hi
        have ir : i ≠ r := fun e => hr (e ▸ hi)
        simp [p,ir]
      rw [eq]
      exact h.1.2 l hl
  have bound := h.2 p ok below r
  simp only [p, if_true] at bound
  by_contra hn
  exact (div_lt_self (lt_of_le_of_ne (nonneg r) (Ne.symm hn)) k1).not_ge bound

lemma MinValid.symmetry (h : MinValid b y) (r : G) :
    y r + y (b-r) = 1 := by
  apply le_antisymm _ (h.1.pair r)
  by_contra! hk
  have hr := h.slack r hk
  have hs := h.slack (b-r) (by rw [sub_sub_cancel, add_comm]; exact hk)
  linarith

lemma MinValid.endpoints (h : MinValid b y) : y 0 = 0 ∧ y b = 1 := by
  have hy : y 0 = 0 := le_antisymm (by simpa using h.path []) (h.1.1 0)
  exact ⟨hy, by simpa [hy] using h.symmetry 0⟩

lemma pair_lower [Fintype G] (h : Valid b z) :
    (Fintype.card G : ℝ) ≤ 2 * ∑ i, z i := by
  have hl := sum_le_sum (s := univ) (fun i _ => h.pair i)
  have eq : ∑ i, z (b-i) = ∑ i, z i := (Equiv.subLeft b).sum_comp z
  simpa [sum_add_distrib, eq, two_mul] using hl

theorem domination [Fintype G] (h : Valid b z) :
    ∃ y ≤ z, Valid b y ∧ y 0 = 0 ∧ y b = 1 ∧
      (∀ i j, y (i+j) ≤ y i + y j) ∧ (∀ i, y i + y (b-i) = 1) ∧
      2 * (∑ i, y i) = (Fintype.card G : ℝ) ∧
      (∀ u, Valid b u → ∑ i, y i ≤ ∑ i, u i) := by
  obtain ⟨y, yz, hy⟩ := exists_minimal h
  have eq : ∑ i, y (b-i) = ∑ i, y i := (Equiv.subLeft b).sum_comp y
  have exactSum : 2 * (∑ i, y i) = (Fintype.card G : ℝ) := by
    have a := sum_congr (s₁ := univ) rfl (fun i _ => hy.symmetry i)
    simpa [sum_add_distrib, eq, two_mul] using a
  refine ⟨y,yz,hy.1,hy.endpoints.1,hy.endpoints.2,hy.subadd,hy.symmetry,exactSum,?_⟩
  intro u hu
  linarith [pair_lower hu]

#print axioms domination
end GenomeLaw
end
