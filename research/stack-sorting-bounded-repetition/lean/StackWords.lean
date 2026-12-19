import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.List.Basic

/-! One pass of Khan's bounded-repetition stack, with its top at the list head. -/
namespace StackWords
open List
variable {α : Type*} [LinearOrder α]

def Sorted (w : List α) : Prop := w.Pairwise (· ≤ ·)

def Has231 (w : List α) : Prop :=
  ∃ a c b : α, b < a ∧ a < c ∧ [a,c,b].Sublist w

def HasRepeat (m : ℕ) (w : List α) : Prop :=
  ∃ a b : α, b < a ∧ (replicate (m+1) a ++ [b]).Sublist w

/-- Pop until the pending x can be pushed. Return (pops in order, remaining stack). -/
def unload (m : ℕ) (x : α) : List α → List α × List α
  | [] => ([], [])
  | y :: ys =>
    if y < x ∨ (y = x ∧ ((y :: ys).takeWhile (· == y)).length = m) then
      let t := unload m x ys
      (y :: t.1, t.2)
    else ([], y :: ys)

def step (m : ℕ) (state : List α × List α) (x : α) : List α × List α :=
  let t := unload m x state.2
  (state.1 ++ t.1, x :: t.2)

def scan (m : ℕ) (w : List α) := w.foldl (step m) ([], [])

def sortPass (m : ℕ) (w : List α) : List α :=
  (scan m w).1 ++ (scan m w).2

variable {m : ℕ} {w s l r o : List α} {a b x : α}

omit [LinearOrder α] in
/-- An occurrence ending in the last position or contained in the old prefix. -/
private theorem sub_snoc {u : List α} :
    (u ++ [b]).Sublist (w ++ [x]) ↔
      (u ++ [b]).Sublist w ∨ (b = x ∧ u.Sublist w) := by
  rw [← reverse_sublist, reverse_append, reverse_append]
  simp only [reverse_singleton, singleton_append, sublist_cons_iff, cons.injEq,
    exists_eq_left', and_assoc, exists_and_left, reverse_sublist]
  rw [← reverse_sublist (l₁ := u ++ [b]) (l₂ := w), reverse_append]
  simp

/-- Whether some copy of a must have been emitted before the drain. -/
def Exposed (m : ℕ) (w : List α) (a : α) : Prop :=
  (∃ c, a < c ∧ [a,c].Sublist w) ∨ m < w.count a

private theorem exposed_snoc :
    Exposed m (w ++ [x]) a ↔
    Exposed m w a ∨ (a ∈ w ∧ a < x) ∨ (a = x ∧ m ≤ w.count a) := by
  have rise (c : α) : [a,c].Sublist (w ++ [x]) ↔
      [a,c].Sublist w ∨ (c = x ∧ a ∈ w) := by
    simpa using (sub_snoc (u := [a]) (b := c) (w := w) (x := x))
  unfold Exposed
  rw [count_append, count_singleton]
  constructor
  · rintro (⟨c,hac,h⟩|h)
    · rcases (rise c).mp h with h'|⟨rfl,ha⟩
      · exact .inl (.inl ⟨c,hac,h'⟩)
      · exact .inr (.inl ⟨ha,hac⟩)
    · by_cases hx : a = x
      · right; right; refine ⟨hx, ?_⟩
        simp [hx] at h ⊢
        omega
      · left; right
        simpa [Ne.symm hx] using h
  · rintro ((⟨c,hac,h⟩|h)|⟨h,hax⟩|⟨rfl,h⟩)
    · exact .inl ⟨c,hac,(rise c).mpr (.inl h)⟩
    · right; omega
    · exact .inl ⟨x,hax,(rise x).mpr (.inr ⟨rfl,h⟩)⟩
    · right; simp; omega

private theorem avoids_snoc :
    (¬ Has231 (w ++ [x]) ∧ ¬ HasRepeat m (w ++ [x])) ↔
    (¬ Has231 w ∧ ¬ HasRepeat m w) ∧ (∀ a, Exposed m w a → a ≤ x) := by
  have triple (a c b : α) : [a,c,b].Sublist (w ++ [x]) ↔
      [a,c,b].Sublist w ∨ (b = x ∧ [a,c].Sublist w) :=
    sub_snoc (u := [a,c]) (b := b)
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨a,c,b,hba,hac,h⟩
      exact h₁ ⟨a,c,b,hba,hac,(triple a c b).mpr (.inl h)⟩
    · rintro ⟨a,b,hba,h⟩
      exact h₂ ⟨a,b,hba,sub_snoc.mpr (.inl h)⟩
    · intro a ha
      apply le_of_not_gt
      intro hxa
      rcases ha with ⟨c,hac,h⟩|h
      · exact h₁ ⟨a,c,x,hxa,hac,(triple a c x).mpr (.inr ⟨rfl,h⟩)⟩
      · exact h₂ ⟨a,x,hxa,sub_snoc.mpr (.inr ⟨rfl,replicate_sublist_iff.mpr h⟩)⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    constructor
    · rintro ⟨a,c,b,hba,hac,h⟩
      rcases (triple a c b).mp h with h'|⟨rfl,h'⟩
      · exact h₁ ⟨a,c,b,hba,hac,h'⟩
      · exact (not_lt_of_ge (h₃ a (.inl ⟨c,hac,h'⟩))) hba
    · rintro ⟨a,b,hba,h⟩
      rcases sub_snoc.mp h with h'|⟨rfl,h'⟩
      · exact h₂ ⟨a,b,hba,h'⟩
      · exact (not_lt_of_ge (h₃ a (.inr (replicate_sublist_iff.mp h')))) hba

/-- In a sorted stack, the count of the minimum is the length of the top run. -/
private theorem run_count (hs : Sorted s) (ha : ∀ z ∈ s, a ≤ z) :
    (s.takeWhile (· == a)).length = s.count a := by
  induction s with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := pairwise_cons.mp hs
    by_cases h : y = a
    · subst y
      have hh := ih ht (fun z hz => ha z (mem_cons_of_mem _ hz))
      simp [hh]
    · have hn : a ∉ y :: ys := by
        intro hm
        rcases mem_cons.mp hm with e|e
        · exact h e.symm
        · exact h (le_antisymm (hy a e) (ha y mem_cons_self))
      rw [count_eq_zero_of_not_mem hn]
      simp [h]

private structure Cut (m : ℕ) (x : α) (s l r : List α) : Prop where
  parts : s = l ++ r
  remaining : ∀ z ∈ r, x ≤ z
  space : r.count x < m
  popped : ∀ z ∈ l, z < x ∨ (z = x ∧ s.count x = m)

private theorem unload_cut (hm : 0 < m) (hs : Sorted s) (hc : ∀ z, s.count z ≤ m) :
    Cut m x s (unload m x s).1 (unload m x s).2 := by
  induction s with
  | nil => rw [unload]; exact ⟨rfl,by simp,by simpa using hm,by simp⟩
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := pairwise_cons.mp hs
    have hrun := run_count hs (a := y) (by
      intro z hz
      rcases mem_cons.mp hz with rfl|h
      · exact le_rfl
      · exact hy _ h)
    rw [unload, hrun]
    split
    next h =>
      have tailcap : ∀ z, ys.count z ≤ m := by
        intro z
        specialize hc z
        rw [count_cons] at hc
        omega
      obtain ⟨hp,hr,hm',hl⟩ := ih ht tailcap
      refine ⟨congrArg (y :: ·) hp,hr,hm',?_⟩
      intro z hz
      rcases mem_cons.mp hz with e|hmem
      · subst z
        rcases h with hlt|⟨rfl,he⟩
        · exact .inl hlt
        · exact .inr ⟨rfl,he⟩
      · rcases hl z hmem with hlt|⟨e,he⟩
        · exact .inl hlt
        · right
          refine ⟨e,?_⟩
          specialize hc x
          rw [count_cons] at hc ⊢
          omega
    next h =>
      have hxy : x ≤ y := le_of_not_gt (fun e => h (.inl e))
      have hr : ∀ z ∈ y :: ys, x ≤ z := by
        intro z hz
        rcases mem_cons.mp hz with rfl|he
        · exact hxy
        · exact le_trans hxy (hy z he)
      refine ⟨rfl,hr,?_,by simp⟩
      change (y :: ys).count x < m
      by_cases e : y = x
      · subst y
        exact Nat.lt_of_le_of_ne (hc x) (fun he => h (.inr ⟨rfl,he⟩))
      · have hn : x ∉ y :: ys := by
          intro hx
          rcases mem_cons.mp hx with hx|hx
          · exact e hx.symm
          · exact e (le_antisymm (hy x hx) hxy)
        rw [count_eq_zero_of_not_mem hn]
        exact hm

/-- Draining immediately after the push inserts x between the popped and retained
parts. This preserves every old comparison and adds only one possible obstruction. -/
private theorem sorted_insert (hl : ∀ z ∈ l, z ≤ x) (hr : ∀ z ∈ r, x ≤ z) :
    Sorted ((o ++ l) ++ x :: r) ↔ Sorted (o ++ (l ++ r)) ∧ (∀ z ∈ o, z ≤ x) := by
  rw [← append_assoc]
  unfold Sorted
  rw [pairwise_append, pairwise_cons, pairwise_append (l₁ := o ++ l) (l₂ := r)]
  constructor
  · rintro ⟨ho,⟨_,hs⟩,h⟩
    exact ⟨⟨ho,hs,fun a ha z hz => h a ha z (mem_cons_of_mem _ hz)⟩,
      fun z hz => h z (mem_append_left _ hz) x mem_cons_self⟩
  · rintro ⟨⟨ho,hs,h⟩,hx⟩
    refine ⟨ho,⟨hr,hs⟩,?_⟩
    intro a ha z hz
    rcases mem_cons.mp hz with rfl|hz
    · exact (mem_append.mp ha).elim (hx a) (hl a)
    · exact h a ha z hz

/-- Input multiplicities split between output and stack. -/
private def Accounts (w o s : List α) : Prop :=
  ∀ a, w.count a = o.count a + s.count a

private theorem emitted_step (hcut : Cut m x s l r)
    (hc : Accounts w o s) (ho : ∀ z, z ∈ o ↔ Exposed m w z) :
    a ∈ o ++ l ↔ Exposed m (w ++ [x]) a := by
  have h := hc a
  rw [hcut.parts, count_append] at h
  rw [mem_append, exposed_snoc, ← ho]
  constructor
  · rintro (h₁|h₁)
    · exact .inl h₁
    have hpos := count_pos_iff.mpr h₁
    rcases hcut.popped a h₁ with ha|⟨e,ha⟩
    · exact .inr (.inl ⟨count_pos_iff.mp (by omega),ha⟩)
    · subst a
      have he := hc x
      exact .inr (.inr ⟨rfl,by omega⟩)
  · intro hex
    by_cases he : a ∈ o
    · exact .inl he
    right
    have hzero := count_eq_zero_of_not_mem he
    apply count_pos_iff.mp
    rcases hex with he'|⟨ha,hax⟩|⟨e,ha⟩
    · contradiction
    · have hn : a ∉ r := fun hmem => (not_lt_of_ge (hcut.remaining _ hmem)) hax
      have hz := count_eq_zero_of_not_mem hn
      have hp := count_pos_iff.mpr ha
      omega
    · subst a
      have hh := hcut.space
      omega

private structure Inv (m : ℕ) (w o s : List α) : Prop where
  ordered : Sorted s
  capacity : ∀ z, s.count z ≤ m
  accounts : Accounts w o s
  emitted : ∀ z, z ∈ o ↔ Exposed m w z
  criterion : Sorted (o ++ s) ↔ ¬ Has231 w ∧ ¬ HasRepeat m w

private theorem extend_inv (h : Inv m w o s) (hc : Cut m x s l r) :
    Inv m (w ++ [x]) (o ++ l) (x :: r) := by
  constructor
  · apply pairwise_cons.mpr
    refine ⟨hc.remaining,?_⟩
    have hs := h.ordered
    rw [hc.parts] at hs
    exact (pairwise_append.mp hs).2.1
  · intro z
    by_cases e : x = z
    · subst z
      rw [count_cons_self]
      exact hc.space
    · rw [count_cons_of_ne e]
      have hcap := h.capacity z
      rw [hc.parts,count_append] at hcap
      omega
  · intro z
    have he := h.accounts z
    rw [hc.parts,count_append] at he
    rw [count_append,count_singleton,count_append,count_cons]
    omega
  · exact fun _ => emitted_step hc h.accounts h.emitted
  · have hl : ∀ z ∈ l, z ≤ x := by
      intro z hz
      rcases hc.popped z hz with h'|⟨rfl,_⟩
      · exact le_of_lt h'
      · exact le_rfl
    rw [sorted_insert hl hc.remaining, ← hc.parts, h.criterion, avoids_snoc]
    simp only [h.emitted]

private theorem scan_inv (hm : 0 < m) (w : List α) :
    Inv m w (scan m w).1 (scan m w).2 := by
  suffices ∀ v : List α, Inv m v.reverse (scan m v.reverse).1 (scan m v.reverse).2 by
    simpa using this w.reverse
  intro v
  induction v with
  | nil =>
    change Inv m [] ([] : List α) []
    constructor
    · exact .nil
    · simp
    · simp [Accounts]
    · simp [Exposed]
    · simp [Sorted, Has231, HasRepeat]
  | cons x xs ih =>
    have cut := unload_cut (x := x) hm ih.ordered ih.capacity
    rw [reverse_cons]
    have hstep : scan m (xs.reverse ++ [x]) = step m (scan m xs.reverse) x := by
      simp [scan]
    rw [hstep]
    exact extend_inv ih cut

theorem emitted_iff (hm : 0 < m) (w : List α) (a : α) :
    a ∈ (scan m w).1 ↔ Exposed m w a := (scan_inv hm w).emitted a

/-- Khan §9(5): both forbidden patterns are scattered subsequences. -/
theorem one_pass_iff (hm : 0 < m) (w : List α) :
    Sorted (sortPass m w) ↔ ¬ Has231 w ∧ ¬ HasRepeat m w :=
  (scan_inv hm w).criterion

theorem tortoise_iff (w : List α) :
    Sorted (sortPass 1 w) ↔ ¬ Has231 w ∧ ¬ ∃ a b : α, b < a ∧ [a,a,b].Sublist w :=
  one_pass_iff (Nat.zero_lt_succ 0) w

/-- For any stabilizing choice as in Khan Lemma 2.3. -/
theorem hare_iff (w : List α) (hm : w.length < m) :
    Sorted (sortPass m w) ↔ ¬ Has231 w := by
  have hn : ¬ HasRepeat m w := by
    rintro ⟨a,b,_,h⟩
    have hl := h.length_le
    simp only [length_append, length_replicate, length_singleton] at hl
    omega
  rw [one_pass_iff (by omega : 0 < m)]
  exact ⟨And.left, fun h => ⟨h, hn⟩⟩

/- A recursive form. Split at the last individual occurrence of the maximum.
Consecutive maxima are allowed, giving empty gaps in this formulation. -/
omit [LinearOrder α] in
private theorem starts_left {p q t : List α} (h : (a :: t).Sublist (p ++ q)) :
    a ∈ p ∨ (a :: t).Sublist q := by
  obtain ⟨u,v,e,hu,hv⟩ := sublist_append_iff.mp h
  rcases append_eq_cons_iff.mp e.symm with ⟨_,ev⟩ | ⟨_,eu,_⟩
  · exact .inr (ev ▸ hv)
  · left
    apply hu.subset
    rw [eu]
    exact mem_cons_self

omit [LinearOrder α] in
private theorem ends_right {p q t : List α} (h : (t ++ [b]).Sublist (p ++ q)) :
    b ∈ q ∨ (t ++ [b]).Sublist p := by
  have rev := h.reverse
  rw [reverse_append, reverse_append, reverse_singleton, singleton_append] at rev
  rcases starts_left rev with hb|hs
  · exact .inl (mem_reverse.mp hb)
  · right
    rw [← reverse_sublist, reverse_append, reverse_singleton, singleton_append]
    exact hs

private theorem hereditary {u v : List α} (h : u.Sublist v)
    (hv : ¬ Has231 v ∧ ¬ HasRepeat m v) : ¬ Has231 u ∧ ¬ HasRepeat m u := by
  constructor
  · rintro ⟨a,c,b,hba,hac,ht⟩
    exact hv.1 ⟨a,c,b,hba,hac,ht.trans h⟩
  · rintro ⟨a,b,hba,ht⟩
    exact hv.2 ⟨a,b,hba,ht.trans h⟩

theorem last_max_iff (hm : 0 < m) (p q : List α) (M : α)
    (hp : ∀ z ∈ p, z ≤ M) (hq : ∀ z ∈ q, z < M) :
    Sorted (sortPass m ((p ++ [M]) ++ q)) ↔
      Sorted (sortPass m p) ∧ Sorted (sortPass m q) ∧
      (q ≠ [] → p.count M < m) ∧
      (∀ a ∈ p, a < M → ∀ b ∈ q, a ≤ b) := by
  simp only [one_pass_iff hm]
  have hmax : ∀ z ∈ p ++ [M], z ≤ M := by
    intro z hz
    rcases mem_append.mp hz with hz|hz
    · exact hp z hz
    · rw [mem_singleton.mp hz]
  constructor
  · intro hw
    have hl := hereditary (sublist_append_left _ _) hw
    refine ⟨hereditary (sublist_append_left _ _) hl,
            hereditary (sublist_append_right _ _) hw,?_,?_⟩
    · intro hn
      obtain ⟨b,hb⟩ := exists_mem_of_ne_nil q hn
      by_contra he
      have many : (replicate (m+1) M).Sublist (p ++ [M]) := by
        apply replicate_sublist_iff.mpr
        simp
        omega
      exact hw.2 ⟨M,b,hq b hb,many.append (singleton_sublist.mpr hb)⟩
    · intro a ha hlt b hb
      apply le_of_not_gt
      intro hba
      have hac := (singleton_sublist.mpr ha).append (Sublist.refl [M])
      exact hw.1 ⟨a,M,b,hba,hlt,hac.append (singleton_sublist.mpr hb)⟩
  · rintro ⟨h₁,h₂,cap,cross⟩
    have hl : ¬ Has231 (p ++ [M]) ∧ ¬ HasRepeat m (p ++ [M]) := by
      apply avoids_snoc.mpr
      refine ⟨h₁,?_⟩
      intro a ha
      apply hp
      rcases ha with ⟨c,_,h⟩ | h
      · exact h.subset mem_cons_self
      · exact count_pos_iff.mp (by omega)
    have ordered : ∀ a ∈ p ++ [M], a < M → ∀ b ∈ q, a ≤ b := by
      intro a ha hlt
      rcases mem_append.mp ha with ha|ha
      · exact cross a ha hlt
      · exact False.elim ((ne_of_lt hlt) (mem_singleton.mp ha))
    constructor
    · rintro ⟨a,c,b,hba,hac,h⟩
      rcases starts_left h with ha|h'
      · rcases ends_right (t := [a,c]) (b := b) h with hb|h'
        · have hc : c ∈ (p ++ [M]) ++ q := h.subset (by simp)
          have hcM : c ≤ M := (mem_append.mp hc).elim (hmax c) (fun e => le_of_lt (hq c e))
          exact (not_lt_of_ge (ordered a ha (lt_of_lt_of_le hac hcM) b hb)) hba
        · exact hl.1 ⟨a,c,b,hba,hac,h'⟩
      · exact h₂.1 ⟨a,c,b,hba,hac,h'⟩
    · rintro ⟨a,b,hba,h⟩
      rcases ends_right h with hb|h'
      · have hstart := h
        rw [replicate_succ, cons_append] at hstart
        rcases starts_left hstart with ha|h'
        · by_cases e : a = M
          · subst a
            have hn : q ≠ [] := by intro e; subst q; simp at hb
            have he := cap hn
            have hnM : M ∉ q := fun z => (lt_irrefl M) (hq M z)
            have many := replicate_sublist_iff.mp ((sublist_append_left _ _).trans h)
            rw [count_append, count_append, count_eq_zero_of_not_mem hnM] at many
            simp at many
            omega
          · exact (not_lt_of_ge (ordered a ha (lt_of_le_of_ne (hmax a ha) e) b hb)) hba
        · apply h₂.2
          refine ⟨a,b,hba,?_⟩
          rw [replicate_succ, cons_append]
          exact h'
      · exact hl.2 ⟨a,b,hba,h'⟩

/-- A failure with no shorter failing subsequence. -/
def MinimalFailure (m : ℕ) (w : List α) : Prop :=
  ¬ Sorted (sortPass m w) ∧
    ∀ v : List α, v.Sublist w → v ≠ w → Sorted (sortPass m v)

private theorem repeat_length (h : HasRepeat m w) : m + 2 ≤ w.length := by
  obtain ⟨a,b,_,hs⟩ := h
  simpa using hs.length_le

private theorem minimal_triple (hm : 0 < m) (hba : b < a) (hax : a < x) :
    MinimalFailure m [a,x,b] := by
  constructor
  · intro h
    exact ((one_pass_iff hm _).mp h).1 ⟨a,x,b,hba,hax,Sublist.refl _⟩
  · intro v hv hne
    have lt : v.length < 3 := Nat.lt_of_not_ge (fun h => hne (hv.eq_of_length_le h))
    apply (one_pass_iff hm v).mpr
    constructor
    · rintro ⟨d,c,e,_,_,h⟩
      exact Nat.not_le_of_lt lt h.length_le
    · intro h
      have hlen := repeat_length h
      omega

private theorem minimal_repeat (hm : 0 < m) (hba : b < a) :
    MinimalFailure m (replicate (m+1) a ++ [b]) := by
  constructor
  · intro h
    exact ((one_pass_iff hm _).mp h).2 ⟨a,b,hba,Sublist.refl _⟩
  · intro v hv hne
    apply (one_pass_iff hm v).mpr
    constructor
    · rintro ⟨d,c,e,hed,hdc,h⟩
      have two : ∀ z ∈ [d,c,e], z = a ∨ z = b := by
        intro z hz
        exact (mem_append.mp ((h.trans hv).subset hz)).imp
          eq_of_mem_replicate mem_singleton.mp
      rcases two d (by simp) with rfl|rfl
      · rcases two c (by simp) with he|he
        · exact (ne_of_lt hdc) he.symm
        · exact lt_asymm hba (he ▸ hdc)
      · rcases two e (by simp) with he|he
        · exact lt_asymm hba (he ▸ hed)
        · exact (ne_of_lt hed) he
    · intro h
      exact hne (hv.eq_of_length_le (by simpa using repeat_length h))

theorem minimal_iff (hm : 0 < m) (w : List α) :
    MinimalFailure m w ↔
      (∃ a c b, b < a ∧ a < c ∧ w = [a,c,b]) ∨
      (∃ a b, b < a ∧ w = replicate (m+1) a ++ [b]) := by
  constructor
  · rintro ⟨hbad,hmin⟩
    by_cases h : Has231 w
    · obtain ⟨a,c,b,hba,hac,hs⟩ := h
      left
      refine ⟨a,c,b,hba,hac,?_⟩
      by_contra he
      exact (minimal_triple hm hba hac).1 (hmin _ hs (Ne.symm he))
    · have hr : HasRepeat m w := by
        by_contra hr
        exact hbad ((one_pass_iff hm w).mpr ⟨h,hr⟩)
      obtain ⟨a,b,hba,hs⟩ := hr
      right
      refine ⟨a,b,hba,?_⟩
      by_contra he
      exact (minimal_repeat hm hba).1 (hmin _ hs (Ne.symm he))
  · rintro (⟨a,c,b,hba,hac,rfl⟩|⟨a,b,hba,rfl⟩)
    · exact minimal_triple hm hba hac
    · exact minimal_repeat hm hba

end StackWords
#print axioms StackWords.one_pass_iff
#print axioms StackWords.emitted_iff
#print axioms StackWords.tortoise_iff
#print axioms StackWords.hare_iff
#print axioms StackWords.last_max_iff
#print axioms StackWords.minimal_iff
