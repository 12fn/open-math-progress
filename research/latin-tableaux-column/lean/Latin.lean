import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm

/-!
# Adding a column to a Latin tableau
Daugherty et al., arXiv:2610.29291v1, Conjecture 6.2.
Rows may have arbitrary positive lengths. All indexing is zero-based.
-/

open Finset Relation
open scoped Classical

noncomputable section

namespace Latin

/-- An injective map fixing the complement of the initial segment [0,n).
Equivalently a permutation of that segment, with canonical padding. -/
structure Row (n : ℕ) where
  val : ℕ → ℕ
  inj : Function.Injective val
  fix : ∀ c, n ≤ c → val c = c

variable {m : ℕ}

theorem Row.bound (r : Row m) {c : ℕ} (hc : c < m) : r.val c < m := by
  by_contra! he
  have := r.inj (r.fix _ he)
  omega

@[ext] theorem Row.ext {r s : Row m} (h : ∀ c, r.val c = s.val c) : r = s := by
  cases r
  cases s
  congr
  exact funext h

instance (n : ℕ) : Fintype (Row n) :=
  Fintype.ofInjective (fun (r : Row n) (c : Fin n) => (⟨r.val c, r.bound c.isLt⟩ : Fin n)) (by
    intro r s he
    apply Row.ext
    intro c
    by_cases hc : c < n
    · exact congrArg Fin.val (congrFun he ⟨c,hc⟩)
    · rw [r.fix c (by omega), s.fix c (by omega)])

variable {h k : ℕ}

abbrev Board (n : Fin h → ℕ) := (i : Fin h) → Row (n i)

/-- Injectivity on the cells present in column c. -/
def Col {n : Fin h → ℕ} (T : Board n) (c : ℕ) : Prop :=
  ∀ i l, c < n i → c < n l → (T i).val c = (T l).val c → i = l

def tableaux (n : Fin h → ℕ) : Finset (Board n) :=
  univ.filter fun T => ∀ c, Col T c

def paddedCount (n : Fin h → ℕ) := (tableaux n).card

/-- Componentwise addition with a k-box column, for h ≤ k. -/
def addColumn (n : Fin h → ℕ) (k : ℕ) (i : Fin k) : ℕ :=
  if hi : i.val < h then n ⟨i.val,hi⟩ + 1 else 1

def wideRows (n : Fin h → ℕ) (i : Fin h) := n i + 1

abbrev Work (n : Fin h → ℕ) := Board (wideRows n)

variable {n : Fin h → ℕ}

/-- The number of short rows is bounded using the original first column. -/
theorem shortRows (pos : ∀ i, 0 < n i) {T : Board n} (ht : T ∈ tableaux n)
    {j : ℕ} (hj : 0 < j) : #{i | n i < j} < j := by
  have hc := (mem_filter.mp ht).2 0
  have hle : #{i | n i < j} ≤ #(range (j-1)) := by
    apply card_le_card_of_injOn (fun i => (T i).val 0)
    · intro i hi
      have hn := (mem_filter.mp hi).2
      exact mem_range.mpr (by dsimp; have := (T i).bound (pos i); omega)
    · intro i _ l _ he
      exact hc i l (pos i) (pos l) he
  rw [card_range] at hle
  omega

/-! ## Reachability for relations with at most one predecessor -/

section Roots
variable {α : Type} {e : α → α → Prop} {r s x y : α}

def Source (e : α → α → Prop) (r : α) : Prop := ∀ x, ¬ e x r

theorem backward (p : ∀ x y z, e x z → e y z → x = y)
    (hr : Source e r) (hy : ReflTransGen e r y) (he : e x y) : ReflTransGen e r x := by
  rcases hy.cases_tail with h | ⟨z,hz,hzy⟩
  · subst y
    exact (hr x he).elim
  · rwa [p x z y he hzy]

theorem uniqueSource (p : ∀ x y z, e x z → e y z → x = y)
    (hr : Source e r) (hs : Source e s)
    (hx : ReflTransGen e r x) (hy : ReflTransGen e s x) : r = s := by
  induction hx with
  | refl =>
    rcases hy.cases_tail with h | ⟨z,_,hz⟩
    · exact h
    · exact (hr z hz).elim
  | tail _ he ih => exact ih (backward p hs hy he)

/-- Too few bad vertices to meet every source's reachable set. -/
theorem goodSource (p : ∀ x y z, e x z → e y z → x = y)
    {roots bad : Finset α} (hr : ∀ r ∈ roots, Source e r)
    (hlt : bad.card < roots.card) :
    ∃ r ∈ roots, ∀ x, ReflTransGen e r x → x ∉ bad := by
  by_contra! ha
  apply (not_le.mpr hlt)
  apply card_le_card_of_forall_subsingleton (ReflTransGen e)
  · intro r hmem
    obtain ⟨x,hx,hbad⟩ := ha r hmem
    exact ⟨x,hbad,hx⟩
  · intro x _ r h1 s h2
    exact uniqueSource p (hr r h1.1) (hr s h2.1) h1.2 h2.2

end Roots

/-! ## One switch -/

/-- All columns except column zero have to be proper throughout. -/
def Old (T : Work n) : Prop := ∀ c, 0 < c → Col T c

def link (T : Work n) (a b : ℕ) (i l : Fin h) : Prop :=
  ∃ c, 0 < c ∧ c < wideRows n i ∧ c < wideRows n l ∧
    (T i).val c = a ∧ (T l).val c = b

variable {T : Work n} {j : ℕ} {r : Fin h}

theorem predUnique (ht : Old T) (a b : ℕ) :
    ∀ i l z, link T a b i z → link T a b l z → i = l := by
  rintro i l z ⟨c,hc,hi,_,he,hz⟩ ⟨d,_,hl,_,hf,hw⟩
  have := (T z).inj (hz.trans hw.symm)
  subst d
  exact ht c hc i l hi hl (he.trans hf.symm)

def roots (T : Work n) := univ.filter fun i => (T i).val 0 = 1

@[simp] theorem mem_roots (i : Fin h) : i ∈ roots T ↔ (T i).val 0 = 1 := by
  simp [roots]

theorem rootSource (j : ℕ) (hr : r ∈ roots T) : Source (link T j 1) r := by
  rintro x ⟨c,hc,_,_,_,he⟩
  exact (ne_of_gt hc) ((T r).inj (he.trans (mem_roots r |>.mp hr).symm))

abbrev seen (T : Work n) (j : ℕ) (r : Fin h) := ReflTransGen (link T j 1) r

structure Safe (T : Work n) (j : ℕ) (r : Fin h) : Prop where
  old : Old T
  root : r ∈ roots T
  long : ∀ i, seen T j r i → j ≤ n i

theorem Safe.only (hs : Safe T j r) (i : Fin h) (hi : seen T j r i) (hm : i ∈ roots T) :
    i = r :=
  uniqueSource (predUnique hs.old j 1) (rootSource j hm) (rootSource j hs.root) .refl hi

theorem Safe.back (hs : Safe T j r) {i l} (hl : seen T j r l) (he : link T j 1 i l) :
    seen T j r i :=
  backward (predUnique hs.old j 1) (rootSource j hs.root) hl he

def flip (pos : ∀ i, 0 < n i) (hs : Safe T j r) : Work n := fun i =>
  if hi : seen T j r i then
    { val := fun c => Equiv.swap 1 j ((T i).val c)
      inj := (Equiv.swap 1 j).injective.comp (T i).inj
      fix := by
        intro c hc
        rw [(T i).fix _ hc]
        have := hs.long i hi
        have := pos i
        unfold wideRows at hc
        exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega) }
  else T i

variable (pos : ∀ i, 0 < n i)

section Switching
variable (hs : Safe T j r)

theorem flip_in {i} (hi : seen T j r i) (c : ℕ) :
    (flip pos hs i).val c = Equiv.swap 1 j ((T i).val c) := by
  simp [flip, hi]

theorem flip_out {i} (hi : ¬ seen T j r i) (c : ℕ) :
    (flip pos hs i).val c = (T i).val c := by
  simp [flip, hi]

/-- An equality across the cut would already have been an equality or a link. -/
theorem noCross {i l} (hi : seen T j r i) (hl : ¬ seen T j r l)
    {c} (hc : 0 < c) (bi : c < wideRows n i) (bl : c < wideRows n l)
    (he : (flip pos hs i).val c = (flip pos hs l).val c) : False := by
  rw [flip_in pos hs hi, flip_out pos hs hl, Equiv.swap_apply_def] at he
  split at he
  · rename_i hv
    exact hl (hs.back hi ⟨c,hc,bl,bi,he.symm,hv⟩)
  · split at he
    · rename_i hv
      exact hl (hi.tail ⟨c,hc,bi,bl,hv,he.symm⟩)
    · exact hl ((hs.old c hc i l bi bl he) ▸ hi)

theorem flip_old : Old (flip pos hs) := by
  intro c hc i l bi bl he
  by_cases hi : seen T j r i <;> by_cases hl : seen T j r l
  · rw [flip_in pos hs hi, flip_in pos hs hl] at he
    exact hs.old c hc i l bi bl ((Equiv.swap 1 j).injective he)
  · exact (noCross pos hs hi hl hc bi bl he).elim
  · exact (noCross pos hs hl hi hc bl bi he.symm).elim
  · rw [flip_out pos hs hi, flip_out pos hs hl] at he
    exact hs.old c hc i l bi bl he

/-- From a switched row, a link can be read in the same direction
by exchanging the roles of the two symbols. -/
theorem flip_link {i l} (hi : seen T j r i) :
    link (flip pos hs) 1 j i l ↔ link T j 1 i l := by
  constructor
  · rintro ⟨c,hc,bi,bl,he,hf⟩
    rw [flip_in pos hs hi] at he
    have hv := (Equiv.swap 1 j).injective (he.trans (Equiv.swap_apply_right 1 j).symm)
    have hl : seen T j r l := by
      by_contra hn
      rw [flip_out pos hs hn] at hf
      exact hn ((hs.old c hc i l bi bl (hv.trans hf.symm)) ▸ hi)
    rw [flip_in pos hs hl] at hf
    exact ⟨c,hc,bi,bl,hv,(Equiv.swap 1 j).injective
      (hf.trans (Equiv.swap_apply_left 1 j).symm)⟩
  · intro e
    have hl := hi.tail e
    obtain ⟨c,hc,bi,bl,he,hf⟩ := e
    exact ⟨c,hc,bi,bl, by rw [flip_in pos hs hi, he, Equiv.swap_apply_right],
      by rw [flip_in pos hs hl, hf, Equiv.swap_apply_left]⟩

theorem recoverSeen (i) : ReflTransGen (link (flip pos hs) 1 j) r i ↔ seen T j r i := by
  constructor
  · intro hp
    induction hp with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail ((flip_link pos hs ih).mp he)
  · intro hp
    induction hp with
    | refl => exact .refl
    | tail hy he ih => exact ih.tail ((flip_link pos hs hy).mpr he)

/-! ## The descending stages -/

/-- Exactly j rows store 1. All other stored symbols are distinct and larger than j. -/
structure Stage (T : Work n) (j : ℕ) : Prop where
  old : Old T
  count : (roots T).card = j
  large : ∀ i, i ∉ roots T → j < (T i).val 0
  unique : ∀ i l, i ∉ roots T → (T i).val 0 = (T l).val 0 → i = l

def levels (n : Fin h → ℕ) (j : ℕ) : Finset (Work n) :=
  univ.filter fun T => Stage T j

@[simp] theorem mem_levels : T ∈ levels n j ↔ Stage T j := by
  simp [levels]

theorem Stage.safe (ht : Stage T j) (small : #{i | n i < j} < j) :
    ∃ r, Safe T j r := by
  obtain ⟨a,ha,hgood⟩ := goodSource (predUnique ht.old j 1)
    (fun _ hm => rootSource j hm) (ht.count ▸ small : #{i | n i < j} < (roots T).card)
  refine ⟨a,ht.old,ha,fun i hi => ?_⟩
  have := hgood i hi
  simpa using this

variable (ht : Stage T j) (hj : 1 < j)

theorem flip_root : (flip pos hs r).val 0 = j := by
  rw [flip_in pos hs .refl, (mem_roots r).mp hs.root, Equiv.swap_apply_left]

include ht hj in
theorem flip_other {i} (hne : i ≠ r) : (flip pos hs i).val 0 = (T i).val 0 := by
  by_cases hi : seen T j r i
  · have hl := ht.large i (fun hm => hne (hs.only i hi hm))
    rw [flip_in pos hs hi, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · exact flip_out pos hs hi 0

include ht hj in
theorem stored_ne (i : Fin h) : (T i).val 0 ≠ j := by
  by_cases hi : i ∈ roots T
  · rw [(mem_roots i).mp hi]
    omega
  · exact ne_of_gt (ht.large i hi)

include ht hj in
theorem flip_detect (i) : (flip pos hs i).val 0 = j ↔ i = r := by
  by_cases hi : i = r
  · subst i
    simp [flip_root]
  · rw [flip_other pos hs ht hj hi]
    simp [hi, stored_ne ht hj i]

include ht hj in
theorem flip_stage : Stage (flip pos hs) (j-1) := by
  have he : roots (flip pos hs) = (roots T).erase r := by
    ext i
    by_cases hi : i = r
    · subst i
      simp [flip_root, ne_of_gt hj]
    · simp [hi, flip_other pos hs ht hj hi]
  refine ⟨flip_old pos hs, ?_, ?_, ?_⟩
  · rw [he]
    have := card_erase_add_one hs.root
    rw [ht.count] at this
    omega
  · intro i hi
    by_cases hr : i = r
    · subst i
      rw [flip_root]
      omega
    · rw [flip_other pos hs ht hj hr]
      have := ht.large i (by simpa [he,hr] using hi)
      omega
  · intro i l hi hval
    by_cases hr : i = r
    · subst i
      exact ((flip_detect pos hs ht hj l).mp (hval.symm.trans (flip_root pos hs))).symm
    · have hl : l ≠ r := by
        intro hh
        subst l
        exact hr ((flip_detect pos hs ht hj i).mp (hval.trans (flip_root pos hs)))
      rw [flip_other pos hs ht hj hr, flip_other pos hs ht hj hl] at hval
      exact ht.unique i l (by simpa [he,hr] using hi) hval

include ht hj in
/-- No two different inputs give the same output, even allowing different
choices of an eligible root. -/
theorem flip_inj {V : Work n} {s : Fin h} (hx : Safe V j s)
    (he : flip pos hs = flip pos hx) : T = V := by
  have hrs : s = r := (flip_detect pos hs ht hj s).mp (by rw [he,flip_root])
  subst s
  funext i
  have same : seen T j r i ↔ seen V j r i := by
    rw [← recoverSeen pos hs, ← recoverSeen pos hx, he]
  apply Row.ext
  intro c
  have eq : (flip pos hs i).val c = (flip pos hx i).val c := by rw [he]
  by_cases hi : seen T j r i
  · rw [flip_in pos hs hi, flip_in pos hx (same.mp hi)] at eq
    exact (Equiv.swap 1 j).injective eq
  · rw [flip_out pos hs hi, flip_out pos hx (mt same.mpr hi)] at eq
    exact eq

include pos in
theorem step (hj : 1 < j) (small : #{i | n i < j} < j) :
    (levels n j).card ≤ (levels n (j-1)).card := by
  apply card_le_card_of_forall_subsingleton
    (fun U V => ∃ a, ∃ hp : Safe U j a, flip pos hp = V)
  · intro U hu
    have hw := mem_levels.mp hu
    obtain ⟨a,ha⟩ := hw.safe small
    exact ⟨_,mem_levels.mpr (flip_stage pos ha hw hj),a,ha,rfl⟩
  · rintro _ _ U ⟨hu,a,ha,he⟩ V ⟨_,b,hb,hf⟩
    exact flip_inj pos ha (mem_levels.mp hu) hj hb (he.trans hf.symm)

end Switching

/-! ## The two ends of the construction -/

/-- Prefix the entry 1. Original zeroes turn into holes (label 0), and the
other old values increase by 1. This is prefixing 0, shifting, and swapping. -/
def startRow (p : 0 < m) (u : Row m) : Row (m+1) where
  val c := Equiv.swap 0 1 (Nat.casesOn c 0 fun d => u.val d + 1)
  inj := by
    intro c d he
    have he' := (Equiv.swap 0 1).injective he
    cases c <;> cases d <;> simp [u.inj.eq_iff] at he' ⊢
    exact he'
  fix := by
    intro c hc
    cases c with
    | zero => exact (Nat.not_succ_le_zero _ hc).elim
    | succ d =>
      change Equiv.swap 0 1 (u.val d + 1) = d+1
      rw [u.fix d (Nat.le_of_succ_le_succ hc)]
      exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

def start (pos : ∀ i, 0 < n i) (U : Board n) : Work n :=
  fun i => startRow (pos i) (U i)

@[simp] theorem start_zero (U : Board n) (i) : (start pos U i).val 0 = 1 :=
  Equiv.swap_apply_left 0 1

theorem start_succ (U : Board n) (i c) :
    (start pos U i).val (c+1) = Equiv.swap 0 1 ((U i).val c + 1) := rfl

theorem start_stage {U : Board n} (hu : U ∈ tableaux n) : Stage (start pos U) h := by
  have he : roots (start pos U) = univ := by ext; simp
  refine ⟨?_, by simp [he], by simp [he], by simp [he]⟩
  intro c hc i l hi hl hv
  cases c with
  | zero => omega
  | succ d =>
    rw [start_succ,start_succ] at hv
    exact (mem_filter.mp hu).2 d i l (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hl) (Nat.succ.inj ((Equiv.swap 0 1).injective hv))

include pos in
theorem initial : paddedCount n ≤ (levels n h).card := by
  apply card_le_card_of_injOn (start pos)
  · intro U hu
    exact mem_levels.mpr (start_stage pos hu)
  · intro U _ V _ he
    funext i
    apply Row.ext
    intro c
    have hv : (start pos U i).val (c+1) = (start pos V i).val (c+1) := by rw [he]
    rw [start_succ,start_succ] at hv
    exact Nat.succ.inj ((Equiv.swap 0 1).injective hv)

def entry (T : Work n) (i : Fin k) (c : ℕ) :=
  if hi : i.val < h then (T ⟨i.val,hi⟩).val c else c

/-- Append the forced singleton if k is one larger than h. -/
def finish (k : ℕ) (T : Work n) : Board (addColumn n k) := fun i =>
  { val := entry T i
    inj := by
      by_cases hi : i.val < h
      · simpa [entry,hi,Function.Injective] using (T ⟨i.val,hi⟩).inj
      · simp [entry,hi,Function.Injective]
    fix := by
      intro c hc
      unfold addColumn at hc
      unfold entry
      split
      · rename_i hi
        exact (T ⟨i.val,hi⟩).fix _ (by simpa [hi,wideRows] using hc)
      · rfl }

theorem finish_inj (hk : h ≤ k) : Function.Injective (finish (n := n) k) := by
  intro U V he
  funext i
  apply Row.ext
  intro c
  have hv : (finish k U (i.castLE hk)).val c = (finish k V (i.castLE hk)).val c := by rw [he]
  simpa [finish,entry,i.isLt] using hv

variable (ht : Stage T j)

include ht in
theorem store_pos (i) : 0 < (T i).val 0 := by
  by_cases hi : i ∈ roots T
  · rw [(mem_roots i).mp hi]
    omega
  · have := ht.large i hi
    omega

include ht in
theorem store_inj (hj : j ≤ 1) : Col T 0 := by
  intro i l _ _ he
  by_cases hi : i ∈ roots T
  · have hl : l ∈ roots T := (mem_roots l).mpr (he ▸ (mem_roots i).mp hi)
    exact card_le_one.mp (ht.count.trans_le hj) i hi l hl
  · exact ht.unique i l hi he

include ht in
theorem finish_mem (hk : k ≤ h+1) (hj : j ≤ 1) : finish k T ∈ tableaux (addColumn n k) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro c i l bi bl he
  change entry T i c = entry T l c at he
  unfold entry at he
  unfold addColumn at bi bl
  by_cases hi : i.val < h <;> by_cases hl : l.val < h <;>
    simp only [hi,hl,dif_pos,dif_neg,not_false_eq_true] at bi bl he
  · have hc : Col T c := by
      by_cases hz : c = 0
      · subst c
        exact store_inj ht hj
      · exact ht.old c (by omega)
    have eq := hc ⟨i.val,hi⟩ ⟨l.val,hl⟩ bi bl he
    exact Fin.ext (congrArg (Fin.val (n := h)) eq)
  · have : c = 0 := by omega
    subst c
    exact (ne_of_gt (store_pos ht ⟨i.val,hi⟩) he).elim
  · have : c = 0 := by omega
    subst c
    exact (ne_of_gt (store_pos ht ⟨l.val,hl⟩) he.symm).elim
  · exact Fin.ext (by omega)

theorem final_bound (hk : h ≤ k) (hk' : k ≤ h+1) (hj : j ≤ 1) :
    (levels n j).card ≤ paddedCount (addColumn n k) := by
  apply card_le_card_of_injOn (finish k)
  · intro U hu
    exact finish_mem (mem_levels.mp hu) hk' hj
  · exact (finish_inj hk).injOn

/-- Daugherty, Fahnestock, Huxtable, Larson, Al Munayes and Peacock,
Conjecture 6.2. The proof works without a monotonicity hypothesis on the
positive row lengths. -/
theorem padded_mono (μ : Fin h → ℕ) (positive : ∀ i, 0 < μ i)
    (hk : h ≤ k) (hk' : k ≤ h + 1) : paddedCount μ ≤ paddedCount (addColumn μ k) := by
  by_cases hem : (tableaux μ).Nonempty
  · obtain ⟨U,hu⟩ := hem
    have go : ∀ j : ℕ, (levels μ j).card ≤ paddedCount (addColumn μ k) := by
      intro d
      induction d with
      | zero => exact final_bound hk hk' (by omega)
      | succ d ih =>
        by_cases hb : d + 1 ≤ 1
        · exact final_bound hk hk' hb
        · exact (step positive (by omega : 1 < d+1) (shortRows positive hu (by omega))).trans ih
    exact (initial positive).trans (go h)
  · simp [paddedCount, not_nonempty_iff_eq_empty.mp hem]

/-! ## Statement with actual permutations of finite initial segments -/

def Row.perm (u : Row m) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun c : Fin m => (⟨u.val c, u.bound c.isLt⟩ : Fin m))
    (Finite.injective_iff_bijective.mp (by
      intro c d he
      exact Fin.ext (u.inj (congrArg Fin.val he))))

def pad (p : Equiv.Perm (Fin m)) : Row m where
  val c := if hc : c < m then (p ⟨c,hc⟩).val else c
  inj := by
    intro c d he
    by_cases hc : c < m <;> by_cases hd : d < m <;> simp [hc,hd] at he
    · have := p.injective (Fin.ext he : p ⟨c,hc⟩ = p ⟨d,hd⟩)
      exact congrArg Fin.val this
    · have := (p ⟨c,hc⟩).isLt
      omega
    · have := (p ⟨d,hd⟩).isLt
      omega
    · exact he
  fix := fun c hc => dif_neg (not_lt.mpr hc)

theorem pad_perm (p : Equiv.Perm (Fin m)) : (pad p).perm = p := by
  ext c
  change (pad p).val c = (p c).val
  simp [pad]

abbrev PermRows (n : Fin h → ℕ) := (i : Fin h) → Equiv.Perm (Fin (n i))

/-- Count tuples of row permutations with no two equal entries in a column. -/
def LT (n : Fin h → ℕ) : ℕ :=
  #{P : PermRows n | ∀ i l c, ∀ hi : c < n i, ∀ hl : c < n l,
    (P i ⟨c,hi⟩).val = (P l ⟨c,hl⟩).val → i = l}

theorem count_eq (n : Fin h → ℕ) : paddedCount n = LT n := by
  apply card_bij (fun U _ i => (U i).perm)
  · intro U hu
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i l c hi hl he
    exact (mem_filter.mp hu).2 c i l hi hl he
  · intro U _ V _ he
    funext i
    apply Row.ext
    intro c
    by_cases hc : c < n i
    · have he' : (U i).perm = (V i).perm := congrFun he i
      exact congrArg Fin.val (DFunLike.congr_fun he' ⟨c,hc⟩)
    · rw [(U i).fix _ (by omega), (V i).fix _ (by omega)]
  · intro P hp
    refine ⟨fun i => pad (P i),mem_filter.mpr ⟨mem_univ _, ?_⟩,funext fun i => pad_perm (P i)⟩
    intro c i l hi hl he
    apply (mem_filter.mp hp).2 i l c hi hl
    simpa [pad,hi,hl] using he

/-- Conjecture 6.2 for the full, labelled count. -/
theorem conjecture_6_2 (μ : Fin h → ℕ) (positive : ∀ i, 0 < μ i)
    (hk : h ≤ k) (hk' : k ≤ h + 1) : LT μ ≤ LT (addColumn μ k) := by
  rw [← count_eq, ← count_eq]
  exact padded_mono μ positive hk hk'

end Latin

#check Latin.conjecture_6_2
#print axioms Latin.conjecture_6_2
