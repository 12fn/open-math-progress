import Trace
open Finset
namespace Indicated.Plane
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {q : ℕ} (D : Plane A B q)

/-- Dominator can finish within the given number of turns. -/
inductive Wins : Finset A → Finset B → ℕ → Prop
  | done {k} : Wins ∅ ∅ k
  | point {X Y k} (a : A) : a ∈ X →
      Wins (X.erase a) (Y \ D.star a) k →
      (∀ b ∈ D.star a, Wins (X \ D.line b) (Y.erase b) k) →
      Wins X Y (k+1)
  | line {X Y k} (b : B) : b ∈ Y →
      Wins (X \ D.line b) (Y.erase b) k →
      (∀ a ∈ D.line b, Wins (X.erase a) (Y \ D.star a) k) →
      Wins X Y (k+1)

variable {D} {X : Finset A} {Y : Finset B} {k s t : ℕ}

lemma Wins.flip (h : D.Wins X Y k) : D.dual.Wins Y X k := by
  induction h with
  | done => exact .done
  | point a ha _ _ h1 h2 => exact .line a ha h1 h2
  | line b hb _ _ h1 h2 => exact .point b hb h1 h2

lemma Wins.lower (h : D.Wins X Y k) : X.card ≤ k := by
  induction h with
  | done => simp
  | point a ha _ _ h1 _ =>
    have := card_erase_add_one ha
    omega
  | @line X Y k b hb _ _ _ h2 =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (D.line b).card by rw [D.onLine]; omega)
    specialize h2 a ha
    by_cases h : a ∈ X
    · have := card_erase_add_one h
      omega
    · rw [erase_eq_of_notMem h] at h2
      omega

lemma loss {a : A} (ha : a ∈ X) :
    (X.erase a).card + (Y \ D.star a).card < X.card + Y.card ∧
    ∀ b ∈ D.star a, (X \ D.line b).card + (Y.erase b).card < X.card + Y.card := by
  constructor
  · have := card_erase_add_one ha
    have := card_le_card (sdiff_subset (s := Y) (t := D.star a))
    omega
  · intro b hb
    have := card_sdiff_add_card_inter X (D.line b)
    have := card_le_card (erase_subset b Y)
    have := card_pos.mpr (show (X ∩ D.line b).Nonempty from
      ⟨a,mem_inter.mpr ⟨ha,(D.inc a b).mp hb⟩⟩)
    omega

lemma cleanup (h : X.card + Y.card ≤ k) : D.Wins X Y k := by
  induction k generalizing X Y with
  | zero =>
    rw [card_eq_zero.mp (show X.card = 0 by omega),card_eq_zero.mp (show Y.card = 0 by omega)]
    exact .done
  | succ k ih =>
    by_cases hx : X.Nonempty
    · obtain ⟨a,ha⟩ := hx
      obtain ⟨h1,h2⟩ := loss (D := D) (Y := Y) ha
      exact .point a ha (ih (by omega)) (fun b hb => ih (by specialize h2 b hb; omega))
    by_cases hy : Y.Nonempty
    · obtain ⟨b,hb⟩ := hy
      obtain ⟨h1,h2⟩ := loss (D := D.dual) (Y := X) hb
      change (Y.erase b).card + (X \ D.line b).card < _ at h1
      change ∀ a ∈ D.line b, (Y \ D.star a).card + (X.erase a).card < _ at h2
      exact .line b hb (ih (by omega)) (fun a ha => ih (by specialize h2 a ha; omega))
    rw [not_nonempty_iff_eq_empty.mp hx,not_nonempty_iff_eq_empty.mp hy]
    exact .done

variable (D) (X) (Y) (s t)

/-- One orientation of the invariants. Use the dual as well. -/
structure Track : Prop where
  tr : D.Trace Y s
  live : ∀ b ∈ Y, q+1 ≤ (X ∩ D.line b).card + t
  zero : t = 0 → X.card + s = v q
  reserve : X.card + s + t + (if t = 0 then 0 else q-s) ≤ v q

def Good (a : A) : Prop :=
  a ∈ X ∧ 0 < (Y ∩ D.star a).card ∧
    ∀ b ∈ D.star a, b ∉ Y → 2 ≤ (X ∩ D.line b).card

variable {D X Y s t}

lemma reply {a : A} (h : D.Good X Y a) {b : B} (hb : b ∈ D.star a) :
    0 < (X ∩ D.line b).card ∧
    (b ∉ Y → 2 ≤ (X ∩ D.line b).card) := by
  exact ⟨card_pos.mpr ⟨a,mem_inter.mpr ⟨h.1,(D.inc a b).mp hb⟩⟩,h.2.2 b hb⟩

lemma Track.init : D.Track univ univ 0 0 := by
  exact ⟨.start,by simp [D.onLine],by simp [D.points],by simp [D.points]⟩

omit [Fintype A] in
lemma er_bound {a : A} (h : X.card + s + t + (if t = 0 then 0 else q-s) ≤ v q)
    (ha : a ∉ X → s < q ∧ 0 < t) :
    (X.erase a).card + (s+1) + t + (if t = 0 then 0 else q-(s+1)) ≤ v q := by
  by_cases mem : a ∈ X
  · have hcard := card_erase_add_one mem
    split_ifs at * <;> omega
  · rw [erase_eq_of_notMem mem]
    specialize ha mem
    split_ifs at * <;> omega

lemma Track.take {a : A} (h : D.Track X Y s t) (u : D.dual.Track Y X t s)
    (gain : 0 < (Y ∩ D.star a).card)
    (adj : a ∉ X → s < q ∧ 0 < t) :
    D.Track (X.erase a) (Y \ D.star a) (s+1) t ∧
    D.dual.Track (Y \ D.star a) (X.erase a) t (s+1) := by
  have case0 (ht : t = 0) : a ∈ X := by
    by_contra ha
    have := adj ha
    omega
  constructor
  · refine ⟨h.tr.take a gain, ?_, ?_, er_bound h.reserve ?_⟩
    · intro b hb
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
      have he : X.erase a ∩ D.line b = X ∩ D.line b := by
        ext p
        simp only [mem_inter, mem_erase]
        have := (D.inc a b).not.mp hn
        aesop
      rw [he]
      exact h.live b hb
    · intro ht
      have := h.zero ht
      have := card_erase_add_one (case0 ht)
      omega
    · intro hn
      exact ⟨(adj hn).1, Nat.pos_of_ne_zero (fun ht => hn (case0 ht))⟩
  · refine ⟨u.tr.shrink (erase_subset ..), ?_, by omega, ?_⟩
    · intro p hp
      obtain ⟨hne,hp⟩ := mem_erase.mp hp
      have hc := u.live p hp
      change q+1 ≤ (Y ∩ D.star p).card + s at hc
      change q+1 ≤ ((Y \ D.star a) ∩ D.star p).card + (s+1)
      have he : (Y \ D.star a) ∩ D.star p = (Y ∩ D.star p) \ D.star a := by
        ext; simp; tauto
      have hh : ((Y ∩ D.star p) ∩ D.star a).card ≤ 1 := by
        rw [← D.join p a hne]
        exact card_le_card (by intro l hl; simp at *; tauto)
      rw [he]
      have := card_sdiff_add_card_inter (Y ∩ D.star p) (D.star a)
      omega
    · have hpart := card_sdiff_add_card_inter Y (D.star a)
      have hr := u.reserve
      by_cases hs : s = 0
      · have hh := u.zero hs
        have hin := card_le_univ (Y ∪ D.star a)
        rw [D.lines] at hin
        have := card_union_add_card_inter Y (D.star a)
        rw [D.through] at this
        split_ifs <;> omega
      · split_ifs at *; omega

lemma stalled {a : A} (bad : ¬ ∃ p, D.Good X Y p)
    (ha : a ∈ X) (live : 0 < (Y ∩ D.star a).card) :
    ∃ b, X ∩ D.line b = {a} := by
  by_contra hn
  apply bad
  refine ⟨a,ha,live,?_⟩
  intro b hb _
  have hm : a ∈ X ∩ D.line b := mem_inter.mpr ⟨ha,(D.inc a b).mp hb⟩
  by_contra! hlt
  apply hn
  exact ⟨b, (eq_singleton_iff_unique_mem.mpr
    ⟨hm, fun c hc => card_le_one.mp (by omega : (X ∩ D.line b).card ≤ 1) c hc a hm⟩)⟩

lemma strict_move (h : D.Track X Y s t) (u : D.dual.Track Y X t s)
    (over : v q < s+t+X.card+Y.card) (big : v q+1 < 2*(X.card+t)) :
    (∃ p, D.Good X Y p) ∧ t < q := by
  have ht : t < q := by
    by_contra! hn
    have := u.tr.bound hn
    omega
  refine ⟨?_,ht⟩
  by_contra bad
  have hr := h.reserve
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Y.card by omega)
  let W := X ∩ D.line b
  have sub : W ⊆ X := inter_subset_left
  have hw := h.live b hb
  change q+1 ≤ W.card + t at hw
  have tr := u.tr.append W sub (by
    intro a ha
    obtain ⟨hx,hl⟩ := mem_inter.mp ha
    exact stalled bad hx (card_pos.mpr ⟨b,mem_inter.mpr ⟨hb,(D.inc _ _).mpr hl⟩⟩))
  have := tr.bound (by omega)
  have := card_sdiff_add_card_eq_card sub
  omega

lemma tie_move (hq : 4 ≤ q) (u : D.dual.Track Y X t s)
    (tie : 2*(X.card+t) = v q+1) (small : s ≤ q) : ∃ p, D.Good X Y p := by
  by_contra bad
  have tr := u.tr.append X (Subset.refl _) (by
    intro a ha
    have h := u.live a ha
    change q+1 ≤ (Y ∩ D.star a).card + s at h
    exact stalled bad ha (by omega))
  have hn : q+2 ≤ t+X.card := by unfold v at tie; nlinarith
  have := tr.strict hq hn
  omega

lemma finish_move (p : A) (hp : D.Good X Y p) (hk : X.card+Y.card ≤ k+2) :
    D.Wins X Y (k+1) := by
  refine .point p hp.1 (cleanup ?_) (fun b hb => cleanup ?_)
  · have := card_erase_add_one hp.1
    have := card_sdiff_add_card_inter Y (D.star p)
    have := hp.2.1
    omega
  · have := card_sdiff_add_card_inter X (D.line b)
    obtain ⟨h1,h2⟩ := reply hp hb
    by_cases hy : b ∈ Y
    · have := card_erase_add_one hy
      omega
    · rw [erase_eq_of_notMem hy]
      specialize h2 hy
      omega

lemma step (h : D.Track X Y s t) (u : D.dual.Track Y X t s)
    (hk : s+t+(k+1) = v q) (over : v q < s+t+X.card+Y.card)
    (big : v q+1 < 2*(X.card+t))
    (ih : ∀ {X' Y' s' t'}, D.Track X' Y' s' t' → D.dual.Track Y' X' t' s' →
      (s' ≤ q ∨ t' ≤ q) → s'+t'+k = v q → D.Wins X' Y' k) :
    D.Wins X Y (k+1) := by
  obtain ⟨⟨a,ha⟩, ht⟩ := strict_move h u over big
  refine .point a ha.1 ?_ ?_
  · obtain ⟨h',u'⟩ := h.take u ha.2.1 (fun hn => (hn ha.1).elim)
    exact ih h' u' (.inr ht.le) (by omega)
  · intro b hb
    have adj : b ∉ Y → t < q ∧ 0 < s := by
      intro hn
      have hc := u.live a ha.1
      change q+1 ≤ (Y ∩ D.star a).card + s at hc
      have hs : (Y ∩ D.star a).card < (D.star a).card := by
        apply card_lt_card
        exact ⟨inter_subset_right, fun sub => hn (mem_inter.mp (sub hb)).1⟩
      rw [D.through] at hs
      omega
    obtain ⟨u',h'⟩ := u.take (a := b) h (reply ha hb).1 adj
    exact ih h' u' (.inr ht) (by omega)

theorem strategy (hq : 4 ≤ q) (h : D.Track X Y s t) (u : D.dual.Track Y X t s)
    (small : s ≤ q ∨ t ≤ q) (hk : s+t+k = v q) : D.Wins X Y k := by
  induction k generalizing s t X Y with
  | zero =>
    have := h.reserve
    have := u.reserve
    exact cleanup (by omega)
  | succ k ih =>
    by_cases stop : X.card + Y.card ≤ k+1
    · exact cleanup stop
    have over : v q < s+t+X.card+Y.card := by omega
    by_cases big : v q+1 < 2*(X.card+t)
    · exact step h u hk over big (fun h u => ih h u)
    by_cases big' : v q+1 < 2*(Y.card+s)
    · have hw := step u h (k := k) (by omega) (by omega) big' (by
        intro Y' X' t' s' u' h' sm he
        exact (ih h' u' sm.symm (by omega)).flip)
      exact hw.flip
    rcases small with hq'|hq'
    · obtain ⟨a,ha⟩ := tie_move hq u (by omega) hq'
      exact finish_move a ha (by omega)
    · obtain ⟨b,hb⟩ := tie_move (D := D.dual) hq h (by omega) hq'
      exact (finish_move (k := k) b hb (by omega)).flip

/-- Exact value for an arbitrary finite projective plane of order at least four. -/
theorem exact_value (D : Plane A B q) (hq : 4 ≤ q) :
    D.Wins univ univ (v q) ∧ ∀ k, D.Wins univ univ k → v q ≤ k := by
  refine ⟨strategy hq Track.init Track.init (.inl (Nat.zero_le _)) (by omega),?_⟩
  intro k hk
  simpa [D.points] using hk.lower

end Indicated.Plane
#print axioms Indicated.Plane.exact_value
