import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat

/-! A400009. All boards carry the induced divisibility order.
No divisor-closure hypothesis is needed. -/
namespace Sieve
open Finset

abbrev Board := Finset ℕ
def board (n : ℕ) : Board := Icc 2 n
def cut (s : Board) (x : ℕ) : Board := s.filter (fun y => ¬x ∣ y)

@[simp] theorem mem_cut {s : Board} {x y : ℕ} :
    y ∈ cut s x ↔ y ∈ s ∧ ¬x ∣ y := mem_filter

theorem smaller {s : Board} {x : ℕ} (hx : x ∈ s) : cut s x ⊂ s :=
  filter_ssubset.mpr ⟨x, hx, fun hn => hn (dvd_refl _)⟩

theorem hole (s : Board) : ∃ k, k ∉ s := by
  obtain ⟨n,hn⟩ := exists_nat_subset_range s
  exact ⟨n, fun h => (lt_irrefl n) (mem_range.mp (hn h))⟩

def mex (s : Board) : ℕ := Nat.find (hole s)

noncomputable def sg (s : Board) : ℕ :=
  mex (s.attach.image fun x => sg (cut s x.val))
termination_by s.card
decreasing_by exact card_lt_card (smaller x.property)

theorem excluded (s : Board) {x : ℕ} (hx : x ∈ s) :
    sg (cut s x) ≠ sg s := by
  rw [sg.eq_def s]
  intro e
  have h := Nat.find_spec (hole (s.attach.image fun z => sg (cut s z.val)))
  exact h (mem_image.mpr ⟨⟨x,hx⟩, mem_attach _ _, e⟩)

theorem attained (s : Board) {m : ℕ} (h : m < sg s) :
    ∃ x ∈ s, sg (cut s x) = m := by
  rw [sg.eq_def s] at h
  obtain ⟨x,_,hx⟩ := mem_image.mp (not_not.mp (Nat.find_min (hole _) h))
  exact ⟨x.val, x.property, hx⟩

theorem determines {s : Board} {g : ℕ}
    (excl : ∀ x ∈ s, sg (cut s x) ≠ g)
    (att : ∀ m < g, ∃ x ∈ s, sg (cut s x) = m) : sg s = g := by
  apply Nat.le_antisymm
  · by_contra! h
    obtain ⟨x,hx,e⟩ := attained s h
    exact excl x hx e
  · by_contra! h
    obtain ⟨x,hx,e⟩ := att _ h
    exact excluded s hx e

theorem iso (s : Board) (f : ℕ → ℕ)
    (ord : ∀ x ∈ s, ∀ y ∈ s, f x ∣ f y ↔ x ∣ y) :
    sg (s.image f) = sg s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have transport (x : ℕ) (hx : x ∈ s) :
        sg (cut (s.image f) (f x)) = sg (cut s x) := by
      have t : cut (s.image f) (f x) = (cut s x).image f := by
        ext z
        simp only [mem_cut, mem_image]
        constructor
        · rintro ⟨⟨y,hy,rfl⟩,hn⟩
          exact ⟨y,⟨hy,fun e => hn ((ord x hx y hy).mpr e)⟩,rfl⟩
        · rintro ⟨y,⟨hy,hn⟩,rfl⟩
          exact ⟨⟨y,hy,rfl⟩,fun e => hn ((ord x hx y hy).mp e)⟩
      rw [t]
      exact ih _ (smaller hx) (fun a ha b hb =>
        ord a (mem_cut.mp ha).1 b (mem_cut.mp hb).1)
    apply determines
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [transport x hx]
      exact excluded s hx
    · intro m hm
      obtain ⟨x,hx,e⟩ := attained s hm
      exact ⟨f x, mem_image_of_mem f hx, (transport x hx).trans e⟩

def fixed (f : ℕ → ℕ) (s : Board) := s.filter fun x => f x = x

@[simp] theorem mem_fixed {f : ℕ → ℕ} {s : Board} {x : ℕ} :
    x ∈ fixed f s ↔ x ∈ s ∧ f x = x := mem_filter

-- Fixed-down-set symmetry. The proof uses only exclusion and attainment.
theorem cancellation (s : Board) (f : ℕ → ℕ)
    (maps : ∀ x ∈ s, f x ∈ s)
    (inv : ∀ x ∈ s, f (f x) = x)
    (ord : ∀ x ∈ s, ∀ y ∈ s, f x ∣ f y ↔ x ∣ y)
    (down : ∀ x ∈ s, ∀ y ∈ s, x ∣ y → f y = y → f x = x) :
    sg s = sg (fixed f s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have restrict (t : Board) (ht : t ⊂ s) (st : ∀ x ∈ t, f x ∈ t) :
        sg t = sg (fixed f t) :=
      ih t ht st (fun x hx => inv x (ht.1 hx))
        (fun x hx y hy => ord x (ht.1 hx) y (ht.1 hy))
        (fun x hx y hy => down x (ht.1 hx) y (ht.1 hy))
    have matched (x : ℕ) (hx : x ∈ s) (e : f x = x) :
        sg (cut s x) = sg (cut (fixed f s) x) := by
      have h : ∀ y ∈ cut s x, f y ∈ cut s x := by
        intro y hy
        obtain ⟨hs,hn⟩ := mem_cut.mp hy
        exact mem_cut.mpr ⟨maps y hs, fun hd =>
          hn ((ord x hx y hs).mp (by rwa [e]))⟩
      rw [restrict _ (smaller hx) h]
      congr 1
      ext z
      simp only [mem_fixed, mem_cut]
      exact and_assoc.trans ((and_congr_right fun _ => and_comm).trans and_assoc.symm)
    apply determines
    · intro x hx
      by_cases e : f x = x
      · rw [matched x hx e]
        exact excluded _ (mem_fixed.mpr ⟨hx,e⟩)
      have hx' : f x ∈ cut s x := by
        refine mem_cut.mpr ⟨maps x hx, fun h => e ?_⟩
        have h' := (ord x hx (f x) (maps x hx)).mpr h
        rw [inv x hx] at h'
        exact Nat.dvd_antisymm h' h
      let t := cut (cut s x) (f x)
      have st : ∀ y ∈ t, f y ∈ t := by
        intro y hy
        obtain ⟨h1,h2⟩ := mem_cut.mp hy
        obtain ⟨h3,h4⟩ := mem_cut.mp h1
        refine mem_cut.mpr ⟨mem_cut.mpr ⟨maps y h3, ?_⟩, mt (ord x hx y h3).mp h4⟩
        intro hd
        exact h2 ((ord (f x) (maps x hx) y h3).mp (by rwa [inv x hx]))
      have same : fixed f t = fixed f s := by
        ext y
        simp only [t, mem_fixed, mem_cut]
        constructor
        · exact fun h => ⟨h.1.1.1,h.2⟩
        · rintro ⟨hy,he⟩
          refine ⟨⟨⟨hy,fun d => e (down x hx y hy d he)⟩,?_⟩,he⟩
          intro hd
          exact e ((inv x hx).symm.trans (down (f x) (maps x hx) y hy hd he)).symm
      have ht : t ⊂ s := (smaller hx').trans (smaller hx)
      have v := restrict t ht st
      rw [same] at v
      exact fun bad => excluded _ hx' (v.trans bad.symm)
    · intro m hm
      obtain ⟨x,hx,hv⟩ := attained _ hm
      obtain ⟨h,e⟩ := mem_fixed.mp hx
      exact ⟨x,h,(matched x h e).trans hv⟩


-- The replay splits the ground set at 5. The tag is the group name
-- (zero for the base). The place is the cofactor, or the original label.
def tag (x : ℕ) : ℕ :=
  ([7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73].find?
    fun p => x % p == 0).getD 0

def place (x : ℕ) := if tag x = 0 then x else x / tag x

set_option maxHeartbeats 4000000 in
theorem pair_test : ∀ i j : Fin 77, let x := i.val; let y := j.val; 2 ≤ x → 2 ≤ y →
    (x ∣ y ↔ (tag x = 0 ∨ tag x = tag y) ∧ place x ∣ place y) := by
  decide +kernel

theorem pair {x y : ℕ} (hx : x ∈ board 76) (hy : y ∈ board 76) :
    x ∣ y ↔ (tag x = 0 ∨ tag x = tag y) ∧ place x ∣ place y :=
  pair_test ⟨x, Nat.lt_succ_of_le (mem_Icc.mp hx).2⟩
    ⟨y, Nat.lt_succ_of_le (mem_Icc.mp hy).2⟩ (mem_Icc.mp hx).1 (mem_Icc.mp hy).1

def decode (k i : ℕ) := if k = 0 then i else k * i

theorem decode_place {x : ℕ} (hx : x ∈ board 76) : decode (tag x) (place x) = x := by
  have h : ∀ i : Fin 77, 2 ≤ i.val → decode (tag i.val) (place i.val) = i.val := by
    decide +kernel
  exact h ⟨x,Nat.lt_succ_of_le (mem_Icc.mp hx).2⟩ (mem_Icc.mp hx).1

def moveTag (σ : ℕ → ℕ) (x : ℕ) := decode (σ (tag x)) (place x)

-- A legal reassignment of all occupied cells. No assumption that σ is
-- a permutation of the entire set of primes.
structure Packing (s : Board) (σ : ℕ → ℕ) : Prop where
  sub : s ⊆ board 76
  valid : ∀ x ∈ s, moveTag σ x ∈ board 76
  tagEq : ∀ x ∈ s, tag (moveTag σ x) = σ (tag x)
  placeEq : ∀ x ∈ s, place (moveTag σ x) = place x
  zero : ∀ x ∈ s, σ (tag x) = 0 ↔ tag x = 0
  inject : ∀ x ∈ s, ∀ y ∈ s, σ (tag x) = σ (tag y) ↔ tag x = tag y

variable {s : Board} {σ : ℕ → ℕ}

theorem Packing.ord (p : Packing s σ) (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s) :
    moveTag σ x ∣ moveTag σ y ↔ x ∣ y := by
  rw [pair (p.valid x hx) (p.valid y hy), pair (p.sub hx) (p.sub hy),
    p.tagEq x hx, p.tagEq y hy, p.zero x hx, p.inject x hx y hy,
    p.placeEq x hx, p.placeEq y hy]

theorem pack (p : Packing s σ) : sg (s.image (moveTag σ)) = sg s :=
  iso s _ p.ord

-- A tag involution preserving occupied places includes in particular
-- swapping two nonzero groups with identical sets of places.
structure Match (s : Board) (σ : ℕ → ℕ) : Prop where
  sub : s ⊆ board 76
  base : σ 0 = 0
  inv : ∀ i, σ (σ i) = i
  same : ∀ x ∈ s, ∃ y ∈ s, tag y = σ (tag x) ∧ place y = place x

theorem Match.transport (p : Match s σ) (x : ℕ) (hx : x ∈ s) :
    moveTag σ x ∈ s ∧ tag (moveTag σ x) = σ (tag x) ∧ place (moveTag σ x) = place x := by
  obtain ⟨y,hy,ht,hc⟩ := p.same x hx
  have e : moveTag σ x = y := by
    unfold moveTag
    rw [← ht, ← hc, decode_place (p.sub hy)]
  rw [e]
  exact ⟨hy,ht,hc⟩

theorem Match.packing (p : Match s σ) : Packing s σ where
  sub := p.sub
  valid x hx := p.sub (p.transport x hx).1
  tagEq x hx := (p.transport x hx).2.1
  placeEq x hx := (p.transport x hx).2.2
  zero x _ := by
    constructor
    · intro h
      rw [← p.inv (tag x), h, p.base]
    · intro h
      rw [h, p.base]
  inject x _ y _ := by
    constructor
    · intro h
      rw [← p.inv (tag x), h, p.inv]
    · exact congrArg σ

def survivors (s : Board) (σ : ℕ → ℕ) := s.filter fun x => σ (tag x) = tag x

theorem cancelGroups (p : Match s σ) : sg s = sg (survivors s σ) := by
  have fixed_iff (x : ℕ) (hx : x ∈ s) : moveTag σ x = x ↔ σ (tag x) = tag x := by
    constructor
    · intro h
      rw [← (p.transport x hx).2.1, h]
    · intro h
      unfold moveTag
      rw [h, decode_place (p.sub hx)]
  have hf : fixed (moveTag σ) s = survivors s σ := by
    ext x
    simp only [mem_fixed, survivors, mem_filter]
    exact and_congr_right (fixed_iff x)
  rw [← hf]
  apply cancellation s _ (fun x hx => (p.transport x hx).1) _ p.packing.ord
  · intro x hx y hy d e
    apply (fixed_iff x hx).mpr
    rcases ((pair (p.sub hx) (p.sub hy)).mp d).1 with h | h
    · rw [h,p.base]
    · rw [h]
      exact (fixed_iff y hy).mp e
  · intro x hx
    change decode (σ (tag (moveTag σ x))) (place (moveTag σ x)) = x
    rw [p.packing.tagEq x hx, p.packing.placeEq x hx, p.inv, decode_place (p.sub hx)]

-- A trace consists of pair removals and repacking steps.
inductive Reduction : Board → Board → Prop where
  | refl (s : Board) : Reduction s s
  | pairs {s : Board} {σ : ℕ → ℕ} (p : Match s σ) : Reduction s (survivors s σ)
  | reassign {s : Board} {σ : ℕ → ℕ} (p : Packing s σ) : Reduction s (s.image (moveTag σ))
  | trans {s t u : Board} : Reduction s t → Reduction t u → Reduction s u

theorem Reduction.sound {a b : Board} (h : Reduction a b) :
    sg b = sg a ∧ b.card ≤ a.card := by
  induction h with
  | refl _ => exact ⟨rfl, le_rfl⟩
  | pairs p => exact ⟨(cancelGroups p).symm, card_filter_le _ _⟩
  | reassign p => exact ⟨pack p, card_image_le⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₂.1.trans ih₁.1, ih₂.2.trans ih₁.2⟩

-- The large, externally evaluated part is specified here. Normalization
-- is allowed before lookup of children, not before choosing an opening.
structure Replay where
  domain : Board → Prop
  norm : Board → Board
  lookup : Board → ℕ
  step : ∀ s, domain s → ∀ x ∈ s,
    Reduction (cut s x) (norm (cut s x)) ∧ domain (norm (cut s x))
  score : ∀ s, domain s →
    lookup s = mex (s.image fun x => lookup (norm (cut s x)))

theorem Replay.correct (r : Replay) (s : Board) (hs : r.domain s) :
    r.lookup s = sg s := by
  suffices h : ∀ n, ∀ t : Board, t.card = n → r.domain t → r.lookup t = sg t from
    h s.card s rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hd
    have eq (x : ℕ) (hx : x ∈ t) : r.lookup (r.norm (cut t x)) = sg (cut t x) := by
      obtain ⟨red, mem⟩ := r.step t hd x hx
      have lt := lt_of_le_of_lt red.sound.2 (card_lt_card (smaller hx))
      rw [ih _ (ht ▸ lt) _ rfl mem, red.sound.1]
    rw [r.score t hd, sg.eq_def t]
    congr 1
    ext m
    simp only [mem_image]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨⟨x,hx⟩,mem_attach _ _,(eq x hx).symm.trans h⟩
    · rintro ⟨x,_,h⟩
      exact ⟨x.val,x.property,(eq x.val x.property).trans h⟩

def labels (n : ℕ) := List.range' 2 (n - 1)

theorem labels_eq {x n : ℕ} : x ∈ labels n ↔ x ∈ board n := by
  rw [labels, List.mem_range', board, mem_Icc]
  simp only [one_mul]
  constructor
  · rintro ⟨i,h,rfl⟩
    omega
  · intro h
    exact ⟨x - 2, by omega, by omega⟩

-- The numerical input. See the text comparison in lean/compare.py.
abbrev Row := ℕ × ℕ × List ℕ
def claims : List Row := [
  (66, 18, [5, 5, 11, 15, 3, 0, 0, 16, 4, 15, 12, 5, 16, 12, 15, 16, 13, 16, 9, 13, 11, 15, 1, 17, 19, 17, 8, 15, 14, 15, 17, 3, 0, 12, 0, 19, 0, 20, 13, 19, 7, 19, 3, 23, 14, 19, 16, 20, 19, 1, 9, 19, 21, 4, 17, 1, 14, 19, 6, 19, 14, 10, 6, 2, 10]),
  (67, 19, [4, 4, 10, 14, 2, 1, 1, 17, 5, 14, 13, 4, 17, 13, 14, 17, 12, 17, 8, 12, 10, 14, 0, 16, 18, 16, 9, 14, 15, 14, 16, 2, 1, 13, 1, 18, 1, 21, 12, 18, 6, 18, 2, 22, 15, 18, 17, 21, 18, 0, 8, 18, 20, 5, 16, 0, 15, 18, 7, 18, 15, 11, 7, 3, 11, 18]),
  (68, 21, [4, 9, 10, 17, 5, 4, 15, 4, 1, 24, 15, 7, 22, 7, 13, 17, 15, 8, 22, 3, 22, 2, 1, 4, 13, 11, 23, 2, 13, 2, 20, 7, 1, 3, 6, 20, 5, 1, 18, 20, 0, 20, 5, 24, 3, 20, 3, 12, 11, 24, 1, 20, 6, 1, 14, 16, 3, 20, 14, 20, 3, 18, 19, 16, 15, 20, 19]),
  (69, 16, [1, 9, 17, 8, 6, 1, 7, 11, 0, 9, 18, 10, 3, 0, 9, 14, 12, 2, 20, 6, 19, 2, 12, 13, 23, 18, 15, 8, 17, 8, 18, 2, 17, 21, 4, 17, 10, 6, 2, 17, 19, 17, 6, 19, 10, 17, 8, 7, 6, 7, 8, 17, 5, 21, 2, 21, 9, 17, 2, 17, 9, 8, 4, 7, 17, 17, 0, 21]),
  (70, 17, [1, 5, 4, 8, 0, 1, 14, 2, 0, 19, 13, 3, 3, 7, 19, 21, 18, 22, 21, 7, 0, 22, 3, 11, 8, 21, 10, 11, 2, 11, 13, 3, 12, 21, 11, 16, 21, 11, 3, 16, 22, 16, 18, 16, 21, 16, 22, 19, 18, 2, 15, 16, 19, 9, 6, 9, 10, 16, 6, 16, 10, 11, 2, 13, 2, 16, 13, 9, 16]),
  (71, 16, [0, 4, 5, 9, 1, 0, 15, 3, 1, 18, 12, 2, 2, 6, 18, 20, 19, 23, 20, 6, 1, 23, 2, 10, 9, 20, 11, 10, 3, 10, 12, 2, 13, 20, 10, 17, 20, 10, 2, 17, 23, 17, 19, 17, 20, 17, 23, 18, 19, 3, 14, 17, 18, 8, 7, 8, 11, 17, 7, 17, 11, 10, 3, 12, 3, 17, 12, 8, 17, 17]),
  (72, 17, [0, 4, 5, 7, 1, 23, 15, 3, 10, 8, 12, 3, 21, 2, 21, 10, 19, 18, 11, 14, 19, 18, 2, 23, 5, 7, 1, 21, 6, 21, 16, 20, 21, 16, 10, 16, 16, 7, 9, 16, 3, 16, 6, 13, 16, 16, 3, 2, 6, 7, 19, 16, 8, 6, 22, 11, 20, 16, 3, 16, 20, 9, 7, 21, 14, 16, 14, 11, 12, 16, 16]),
  (73, 16, [1, 5, 4, 6, 0, 22, 14, 2, 11, 9, 13, 2, 20, 3, 20, 11, 18, 19, 10, 15, 18, 19, 3, 22, 4, 6, 0, 20, 7, 20, 17, 21, 20, 17, 11, 17, 17, 6, 8, 17, 2, 17, 7, 12, 17, 17, 2, 3, 7, 6, 18, 17, 9, 7, 23, 10, 21, 17, 2, 17, 21, 8, 6, 20, 15, 17, 15, 10, 13, 17, 17, 17]),
  (74, 21, [1, 8, 3, 14, 5, 2, 2, 4, 2, 13, 19, 17, 14, 16, 16, 2, 7, 11, 7, 12, 10, 11, 9, 18, 15, 9, 5, 17, 12, 17, 11, 19, 4, 11, 9, 17, 23, 15, 10, 20, 6, 20, 12, 7, 23, 20, 12, 20, 20, 22, 9, 20, 0, 17, 11, 18, 16, 20, 6, 20, 16, 14, 9, 1, 20, 20, 0, 18, 3, 20, 10, 20, 16]),
  (75, 6, [2, 8, 5, 14, 12, 23, 4, 13, 7, 15, 17, 5, 11, 16, 20, 7, 21, 10, 12, 10, 17, 10, 1, 18, 16, 20, 20, 0, 19, 0, 10, 24, 20, 18, 3, 0, 9, 14, 3, 7, 5, 7, 18, 21, 9, 7, 19, 22, 15, 15, 0, 7, 22, 21, 15, 5, 1, 7, 15, 7, 1, 18, 3, 18, 0, 7, 1, 5, 5, 7, 14, 7, 1, 21]),
  (76, 1, [2, 3, 5, 8, 14, 20, 9, 21, 20, 0, 19, 8, 7, 10, 18, 10, 23, 10, 23, 18, 10, 7, 20, 9, 6, 11, 15, 23, 5, 23, 11, 7, 9, 16, 12, 23, 9, 24, 16, 0, 17, 0, 22, 13, 20, 0, 22, 25, 5, 12, 12, 0, 17, 6, 22, 12, 22, 0, 13, 0, 22, 12, 16, 3, 21, 0, 6, 13, 10, 0, 24, 0, 22, 0, 6])
]

theorem checkedMex : ∀ q ∈ claims, q.2.1 ∉ q.2.2 ∧
    ∀ m ∈ List.range q.2.1, m ∈ q.2.2 := by
  decide +kernel

-- Exact scope of the computational premise of the final theorem.
def Covers (r : Replay) : Prop := ∀ q ∈ claims,
    (∀ x ∈ board q.1, Reduction (cut (board q.1) x) (r.norm (cut (board q.1) x)) ∧
      r.domain (r.norm (cut (board q.1) x))) ∧
    (labels q.1).map (fun x => r.lookup (r.norm (cut (board q.1) x))) = q.2.2

theorem checkedRows (r : Replay) (hr : Covers r) (q : Row) (hq : q ∈ claims) :
    sg (board q.1) = q.2.1 ∧
    (labels q.1).map (fun x => sg (cut (board q.1) x)) = q.2.2 := by
  obtain ⟨red, vals⟩ := hr q hq
  have hv : (labels q.1).map (fun x => sg (cut (board q.1) x)) = q.2.2 := by
    refine Eq.trans (List.map_congr_left ?_) vals
    intro x hx
    obtain ⟨h,hd⟩ := red x (labels_eq.mp hx)
    exact h.sound.1.symm.trans (r.correct _ hd).symm
  refine ⟨?_,hv⟩
  obtain ⟨neg,pos⟩ := checkedMex q hq
  rw [← hv] at neg pos
  apply determines
  · intro x hx h
    exact neg (List.mem_map.mpr ⟨x, labels_eq.mpr hx, h⟩)
  · intro m hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (pos m (List.mem_range.mpr hm))
    exact ⟨x,labels_eq.mp hx,e⟩

theorem extension (r : Replay) (hr : Covers r) :
    (List.range' 66 11).map (fun n => sg (board n)) =
    [18,19,21,16,17,16,17,16,21,6,1] := by
  have ix : claims.map Prod.fst = List.range' 66 11 := by decide +kernel
  rw [← ix, List.map_map]
  have e : claims.map ((fun n => sg (board n)) ∘ Prod.fst) =
      claims.map (fun q => q.2.1) :=
    List.map_congr_left (fun q hq => (checkedRows r hr q hq).1)
  rw [e]
  decide +kernel

#print axioms pair_test
#print axioms cancellation
#print axioms Replay.correct
#print axioms checkedMex
#print axioms extension

-- Independent check of the producer's other shortcut. This part of
-- the formalization makes no numerical replay assumption.
def toggle (v : ℕ) := if v % 2 = 0 then v + 1 else v - 1

theorem twice (v : ℕ) : toggle (toggle v) = v := by
  unfold toggle
  split_ifs <;> omega

theorem isolated (a : ℕ) (s : Board)
    (h : ∀ x ∈ s, ¬ x ∣ a ∧ ¬ a ∣ x) :
    sg (insert a s) = toggle (sg s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have itself : cut (insert a s) a = s := by
      ext y
      rw [mem_cut, mem_insert]
      constructor
      · rintro ⟨rfl | hy, hn⟩
        · exact False.elim (hn (dvd_refl _))
        · exact hy
      · exact fun hy => ⟨Or.inr hy, (h y hy).2⟩
    have rest (x : ℕ) (hx : x ∈ s) :
        sg (cut (insert a s) x) = toggle (sg (cut s x)) := by
      have e : cut (insert a s) x = insert a (cut s x) := by
        ext y
        rw [mem_cut, mem_insert, mem_insert, mem_cut]
        constructor
        · rintro ⟨rfl | hy, hn⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy,hn⟩
        · rintro (rfl | ⟨hy, hn⟩)
          · exact ⟨Or.inl rfl, (h x hx).1⟩
          · exact ⟨Or.inr hy,hn⟩
      rw [e]
      exact ih _ (smaller hx) fun y hy => h y (mem_cut.mp hy).1
    apply determines
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [itself]
        unfold toggle
        split <;> omega
      · rw [rest x hx]
        intro e
        have he := congrArg toggle e
        rw [twice, twice] at he
        exact excluded s hx he
    · intro m hm
      by_cases e : m = sg s
      · exact ⟨a, mem_insert_self _ _, by rw [itself, e]⟩
      have lt : toggle m < sg s := by
        unfold toggle at *
        split_ifs at * <;> omega
      obtain ⟨x,hx,hv⟩ := attained s lt
      exact ⟨x, mem_insert_of_mem hx, by rw [rest x hx, hv, twice]⟩

theorem primeSteps :
    sg (board 67) = toggle (sg (board 66)) ∧
    sg (board 71) = toggle (sg (board 70)) ∧
    sg (board 73) = toggle (sg (board 72)) := by
  have step (n : ℕ) (e : board (n+1) = insert (n+1) (board n))
      (h : ∀ x ∈ board n, ¬ x ∣ (n+1) ∧ ¬ (n+1) ∣ x) :
      sg (board (n+1)) = toggle (sg (board n)) :=
    e ▸ isolated (n+1) (board n) h
  exact ⟨step 66 (by decide +kernel) (by decide +kernel),
    step 70 (by decide +kernel) (by decide +kernel),
    step 72 (by decide +kernel) (by decide +kernel)⟩

#print axioms primeSteps
end Sieve
