import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

open Finset
abbrev W := List Bool

-- Differences through the end of the shorter string.
def dist : W → W → ℕ
  | a::x, b::y => (if a = b then 0 else 1) + dist x y
  | _, _ => 0

def cube : ℕ → Finset W
  | 0 => {[]}
  | n+1 => ((cube n).image (List.cons false)) ∪ ((cube n).image (List.cons true))

@[simp] theorem mem_cube (x : W) (n : ℕ) : x ∈ cube n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [cube]
  | succ n ih =>
    cases x with
    | nil => simp [cube]
    | cons b x => cases b <;> simp [cube, ih, and_comm]

def slice (A : Finset W) (n : ℕ) (b : Bool) := (cube n).filter fun x => b::x ∈ A

theorem split_card {A : Finset W} {n : ℕ} (ha : A ⊆ cube (n+1)) :
    A.card = (slice A n false).card + (slice A n true).card := by
  have e : A = ((slice A n false).image (List.cons false)) ∪
      ((slice A n true).image (List.cons true)) := by
    ext w
    have t := fun h => mem_cube w _ |>.mp (ha h)
    cases w with
    | nil => simp_all
    | cons b x => cases b <;> simp [slice] at * <;> grind
  have d : Disjoint ((slice A n false).image (List.cons false))
      ((slice A n true).image (List.cons true)) := by
    simp [disjoint_left]
  conv => lhs; rw [e, card_union_of_disjoint d, card_image_of_injective _ List.cons_injective,
    card_image_of_injective _ List.cons_injective]

@[simp] theorem card_cube (n : ℕ) : (cube n).card = 2^n := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [split_card (Subset.refl _)]
    have hs (b) : slice (cube (n+1)) n b = cube n := by ext; simp [slice]
    rw [hs, hs, ih, pow_succ, mul_two]

@[simp] theorem dist_self (x : W) : dist x x = 0 := by
  induction x <;> simp_all [dist]

def Covers (A B : Finset W) (n : ℕ) :=
  ∀ x ∈ A, ∀ y ∈ cube n, dist x y ≤ 1 → y ∈ B

-- Twice the closed-ball bound, with the binomial term moved to the right.
theorem balls (n : ℕ) (A B : Finset W) (ha : A ⊆ cube n) (hb : B ⊆ cube n)
    (pos : 0 < A.card) (hc : Covers A B n) :
    2 * n * A.card + 2 + A.card ≤ 2 * B.card + A.card^2 := by
  induction n generalizing A B with
  | zero =>
    have ab := card_le_card (show A ⊆ B from fun x hx => hc x hx x (ha hx) (by simp))
    have h := card_le_card ha
    simp at h
    have : A.card = 1 := by omega
    rw [this] at *
    omega
  | succ n ih =>
    have cross (b : Bool) : (slice A n b).card ≤ (slice B n (!b)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨h, h'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h, hc _ h' _ (by simpa using h) (by cases b <;> simp [dist])⟩
    have recb (b : Bool) (p : 0 < (slice A n b).card) :=
      ih (slice A n b) (slice B n b) (filter_subset ..) (filter_subset ..) p (by
        intro x hx y hy hd
        exact mem_filter.mpr ⟨hy, hc _ (mem_filter.mp hx).2 _ (by simpa using hy)
          (by simpa [dist] using hd)⟩)
    rw [split_card ha] at pos ⊢
    rw [split_card hb]
    by_cases f : (slice A n false).card = 0
    · have r := recb true (by omega)
      rw [f]
      have k := cross true; simp only [Bool.not_true] at k; linarith
    by_cases t : (slice A n true).card = 0
    · have r := recb false (by omega)
      rw [t]
      have k := cross false; simp only [Bool.not_false] at k; linarith
    have pf : 1 ≤ (slice A n false).card := by omega
    have pt : 1 ≤ (slice A n true).card := by omega
    nlinarith [recb true pt, recb false pf,
      Nat.mul_le_mul (show 1 ≤ (slice A n false).card from pf) pt,
      Nat.sub_add_cancel pf, Nat.sub_add_cancel pt,
      Nat.zero_le (((slice A n true).card-1)*((slice A n false).card-1))]

theorem dist_take (x y : W) (n : ℕ) (hx : n ≤ x.length) (hy : n ≤ y.length) :
    dist x y = dist (x.take n) (y.take n) + dist (x.drop n) (y.drop n) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      cases y with
      | nil => simp at hy
      | cons c y =>
        simp at hx hy
        simp [dist, ih x y hx hy, add_assoc]

theorem dist_le (x y : W) : dist x y ≤ x.length ∧ dist x y ≤ y.length := by
  induction x generalizing y with
  | nil => simp [dist]
  | cons b x ih =>
    cases y with
    | nil => simp [dist]
    | cons c y => have := ih y; simp [dist]; split <;> omega

def Good (C : Finset W) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y

theorem row_count {S : Finset W} {n : ℕ} (hs : S ⊆ cube (n+1)) (gs : Good S) :
    S.card = (S.image List.tail).card ∧ S.image List.tail ⊆ cube n := by
  constructor
  · symm
    apply card_image_iff.mpr
    intro x hx y hy e
    by_contra ne
    have d := gs x hx y hy ne
    cases x <;> cases y <;> simp [dist] at d
    simp at e
    rw [e, dist_self] at d
    split at d <;> omega
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    simp [(mem_cube ..).mp (hs hw)]

-- Keep the first s bits and all but the last of the remaining q+1 bits.
theorem capacity {D : Finset W} {s q : ℕ} (hd : D ⊆ cube (s+q+1)) (gd : Good D) :
    D.card ≤ (D.image (List.take s)).card * 2^q := by
  let F (x : W) := (x.take s, (x.drop s).take q)
  have e : D.card ≤ ((D.image (List.take s)) ×ˢ cube q).card := by
    apply card_le_card_of_injOn F
    · intro x hx
      have l := (mem_cube ..).mp (hd hx)
      exact mem_product.mpr ⟨mem_image_of_mem _ hx, by simp [F, l]; omega⟩
    · intro x hx y hy eq
      have lx := (mem_cube ..).mp (hd hx)
      have ly := (mem_cube ..).mp (hd hy)
      have same : x.take (s+q) = y.take (s+q) := by
        simp [F] at eq
        rw [List.take_add, List.take_add, eq.1, eq.2]
      by_contra ne
      have d := gd _ hx _ hy ne
      rw [dist_take x y (s+q) (by omega) (by omega), same, dist_self] at d
      have r := (dist_le (x.drop (s+q)) (y.drop (s+q))).1
      simp [lx] at r
      omega
  simpa using e


-- Rows are indexed by tails. B is vacant, U is used, A is used twice.
theorem profile {S D : Finset W} {n q : ℕ} (hs : S ⊆ cube (n+1))
    (hd : D ⊆ cube (n+1+q+1)) (g : Good (S ∪ D)) :
    ∃ k r : ℕ, k + S.card = 2^n ∧ r ≤ k ∧ D.card ≤ (k+r)*2^q ∧
      ∀ m : ℕ, 0 < m → m ≤ r → 2*n*m + 2 + m ≤ 2*k + m^2 := by
  let P := D.image (List.take (n+1))
  let B := cube n \ S.image List.tail
  let U := slice P n false ∪ slice P n true
  let A := slice P n false ∩ slice P n true
  have hp : P ⊆ cube (n+1) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    simp [(mem_cube ..).mp (hd hw)]; omega
  have sep (x : W) (hx : x ∈ P) (y : W) (hy : y ∈ S) : 2 ≤ dist x y := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    have ly := (mem_cube ..).mp (hs hy)
    have lw := (mem_cube ..).mp (hd hw)
    have ne : w ≠ y := by intro e; rw [e] at lw; omega
    have d := g w (mem_union_right _ hw) y (mem_union_left _ hy) ne
    rw [dist_take w y (n+1) (by omega) ly.ge, List.take_of_length_le ly.le,
      List.drop_eq_nil_of_le ly.le] at d
    have h0 := (dist_le (w.drop (n+1)) []).2
    simp at h0
    simpa [h0] using d
  have sub (b : Bool) : slice P n b ⊆ B := by
    intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨h, ?_⟩
    intro he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    have d := sep _ h' _ hw
    cases w <;> simp [dist] at d
    split at d <;> omega
  have au : A ⊆ U := inter_subset_left.trans subset_union_left
  have ub : U ⊆ B := union_subset (sub false) (sub true)
  have bc : B ⊆ cube n := sdiff_subset
  have cov : Covers A B n := by
    intro x hx y hy d
    refine mem_sdiff.mpr ⟨hy, ?_⟩
    intro he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    cases w with
    | nil => simp at d; have := hs hw; simp at this
    | cons b w =>
      have h : b::x ∈ P := by
        cases b
        · exact (mem_filter.mp (mem_inter.mp hx).1).2
        · exact (mem_filter.mp (mem_inter.mp hx).2).2
      have hh := sep _ h _ hw
      simp [dist] at hh
      simp at d
      omega
  obtain ⟨eq, ss⟩ := row_count hs (fun x hx y hy => g x (mem_union_left _ hx) y (mem_union_left _ hy))
  refine ⟨B.card, A.card, ?_, card_le_card (au.trans ub), ?_, ?_⟩
  · rw [eq, card_sdiff_add_card_eq_card ss, card_cube]
  · have dp := capacity hd (fun x hx y hy => g x (mem_union_right _ hx) y (mem_union_right _ hy))
    have e : P.card = U.card + A.card := by
      rw [split_card hp, ← card_union_add_card_inter]
    exact dp.trans (Nat.mul_le_mul_right _ (e.le.trans (Nat.add_le_add_right (card_le_card ub) _)))
  · intro m pos le
    obtain ⟨T, ht, et⟩ := exists_subset_card_eq le
    rw [← et] at pos ⊢
    exact balls n T B (ht.trans (au.trans (ub.trans bc))) bc pos
      (fun x hx => cov x (ht hx))

theorem growth (H : ℕ) (h : 6 ≤ H) : 7*(H+1) ≤ 2^H := by
  induction H, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem factor (j : ℕ) (p : 1 ≤ j) : 3*(j+1)+2 ≤ 4*2^j ∧ 2*(j+2) ≤ 3*2^j := by
  induction j, p using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

set_option maxHeartbeats 800000 in
-- Short depth n+1, long depth n+q+2, reference depth H+1.
theorem lower (H n q a b k r : ℕ) (h : 6 ≤ H) (tot : a+b = 2^H+(H+1))
    (ek : k+a = 2^n) (rk : r ≤ k) (cap : b ≤ (k+r)*2^q)
    (ball : ∀ m : ℕ, 0 < m → m ≤ r → 2*n*m + 2 + m ≤ 2*k + m^2) :
    (H+1)*(a+b) + 4*(H+1) ≤ (n+1)*a + (n+1+q+1)*b := by
  have big := growth H h
  rcases lt_trichotomy n H with lt|eq|gt
  · let j := H-n
    have ej : H = n+j := by dsimp [j]; omega
    have jp : 1 ≤ j := by omega
    have ex : (k+a)*2^j = 2^H := by rw [ek, ← pow_add, ← ej]
    have fa := factor j jp
    have ab : a * 2^j ≤ 2^H := by rw [← ex]; gcongr; omega
    have qj : j ≤ q := by
      by_contra! bad
      have pp : 2*2^q ≤ 2^j := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by decide) bad
      have bb : b ≤ k*2^j := by
        calc
          b ≤ (k+r)*2^q := cap
          _ ≤ (k+k)*2^q := Nat.mul_le_mul_right _ (by omega)
          _ = k*(2*2^q) := by ring
          _ ≤ k*2^j := Nat.mul_le_mul_left _ pp
      have aa : a ≤ a*2^j := Nat.le_mul_of_pos_right _ (by positivity)
      rw [add_mul] at ex
      omega
    rcases qj.eq_or_lt with eq|lq
    · rw [eq] at fa ex ej
      have bb : b ≤ (k+k)*2^q := cap.trans (Nat.mul_le_mul_right _ (by omega))
      rw [ej] -- replace H in the goal
      linarith only [tot, big, ej, ex, bb, Nat.mul_le_mul_right a fa.1]
    · rw [ej]
      linarith only [Nat.mul_le_mul_right b lq, Nat.mul_le_mul_right a fa.2, ab, big, ej, tot]
  · subst n
    have gap (le : 1 ≤ r) : H+1 ≤ k := by have := ball 1 (by decide) le; omega
    by_cases q0 : q = 0
    · subst q
      simp at cap
      have c := ball (H+1) (by omega) (by omega)
      have bk : 3*(H+1) ≤ k := by nlinarith
      linarith
    by_cases large : H+1 ≤ k
    · linarith [Nat.mul_le_mul_right b (show 1 ≤ q by omega)]
    have r0 : r = 0 := by by_contra bad; exact large (gap (by omega))
    rw [r0, add_zero] at cap
    by_cases small : q ≤ 2
    · interval_cases q <;> norm_num at cap <;> linarith
    linarith [Nat.mul_le_mul_right b (show 3 ≤ q by omega)]
  · linarith [Nat.mul_le_mul_right (a+b) gt, Nat.zero_le (q*b)]

def cost (C : Finset W) := ∑ x ∈ C, x.length
def Two (C : Finset W) := ∃ s t : ℕ, ∀ x ∈ C, x.length = s ∨ x.length = t

theorem flat_cost {T : Finset W} {l : ℕ} (ht : T ⊆ cube l) : cost T = l * T.card := by
  unfold cost
  rw [sum_congr rfl (show ∀ x ∈ T, x.length = l from fun x hx => (mem_cube ..).mp (ht hx))]
  simp [mul_comm]

theorem two_lower (H : ℕ) (h : 6 ≤ H) (C : Finset W) (gc : Good C)
    (size : C.card = 2^H+(H+1)) (two : Two C) :
    (H+1)*C.card + 4*(H+1) ≤ cost C := by
  have pos (x) (hx : x ∈ C) : 0 < x.length := by
    by_contra! e
    have sc : C ⊆ {x} := by
      intro y hy
      rw [mem_singleton]
      by_contra ne
      have := gc _ hy _ hx ne
      have := (dist_le y x).2
      omega
    have := card_le_card sc
    simp at this
    have := growth H h
    omega
  obtain ⟨s,t,p⟩ := two
  obtain ⟨n,q,lev⟩ : ∃ n q : ℕ, ∀ x ∈ C, x.length = n+1 ∨ x.length = n+1+q+1 := by
    refine ⟨max 1 (min s t) - 1, max s t - max 1 (min s t) - 1, ?_⟩
    intro x hx
    have := p x hx
    have := pos x hx
    omega
  let S := C.filter (fun x => x.length = n+1)
  let D := C.filter (fun x => x.length ≠ n+1)
  have e : S ∪ D = C := by ext; simp [S, D]; tauto
  have d : Disjoint S D := by simp [disjoint_left, S, D]; tauto
  have hs : S ⊆ cube (n+1) := fun x hx => (mem_cube ..).mpr (mem_filter.mp hx).2
  have hd : D ⊆ cube (n+1+q+1) := fun x hx =>
    (mem_cube ..).mpr ((lev x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2)
  obtain ⟨k,r,ek,rk,cap,ball⟩ := profile hs hd (by rwa [e])
  have cs : C.card = S.card + D.card := by rw [← e, card_union_of_disjoint d]
  have ec : cost C = cost S + cost D := by unfold cost; rw [← e, sum_union d]
  rw [ec, flat_cost hs, flat_cost hd, cs]
  exact lower H n q _ _ k r h (cs.symm.trans size) ek rk cap ball
#print axioms two_lower

-- Odd words around the zero center give both upper bounds.
def wt : W → ℕ
  | [] => 0
  | b::x => (if b then 1 else 0) + wt x

def level (n w : ℕ) := (cube n).filter fun x => wt x = w
def parity (n p : ℕ) := (cube n).filter fun x => wt x % 2 = p

theorem zero_level (n : ℕ) : (level n 0).card = 1 := by
  induction n with
  | zero => have e : level 0 0 = {[]} := by ext x; simp [level, cube]; grind [wt]
            rw [e, card_singleton]
  | succ n ih =>
    rw [split_card (show level (n+1) 0 ⊆ cube (n+1) from filter_subset ..)]
    have e : slice (level (n+1) 0) n false = level n 0 := by ext; simp [slice, level, wt]
    have f : slice (level (n+1) 0) n true = ∅ := by ext; simp [slice, level, wt]
    simp [e,f,ih]

theorem one_level (n : ℕ) : (level n 1).card = n := by
  induction n with
  | zero => simp [level, cube, wt]
  | succ n ih =>
    rw [split_card (show level (n+1) 1 ⊆ cube (n+1) from filter_subset ..)]
    have e : slice (level (n+1) 1) n false = level n 1 := by ext; simp [slice, level, wt]
    have f : slice (level (n+1) 1) n true = level n 0 := by ext; simp [slice, level, wt]
    rw [e,f,ih,zero_level]

theorem half (n : ℕ) : (parity (n+1) 1).card = 2^n := by
  rw [split_card (show parity (n+1) 1 ⊆ cube (n+1) from filter_subset ..)]
  have e : slice (parity (n+1) 1) n false = parity n 1 := by ext; simp [slice, parity, wt]
  have f : slice (parity (n+1) 1) n true = cube n \ parity n 1 := by
    ext; simp [slice, parity, wt]; omega
  rw [e, f, add_comm, card_sdiff_add_card_eq_card (show parity n 1 ⊆ cube n from filter_subset ..),card_cube]

theorem dist_symm (x y : W) : dist x y = dist y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons b x ih => cases y <;> simp [dist, ih, eq_comm]

theorem same_parity {x y : W} (l : x.length = y.length) (w : wt x % 2 = wt y % 2)
    (ne : x ≠ y) : 2 ≤ dist x y := by
  suffices ∀ u v : W, u.length = v.length →
      (dist u v = 0 → u = v) ∧ (dist u v + wt u + wt v) % 2 = 0 by
    obtain ⟨e,d⟩ := this x y l
    have := mt e ne
    omega
  intro u
  induction u with
  | nil => intro v; cases v <;> simp [dist,wt]
  | cons b u ih =>
    intro v
    cases v with
    | nil => simp
    | cons c v =>
      simp only [List.length_cons, Nat.succ.injEq]
      intro len
      obtain ⟨e,d⟩ := ih v len
      cases b <;> cases c <;> simp [wt,dist] <;> first | omega | exact ⟨e, by omega⟩

theorem dist_app (x y u v : W) (l : x.length = y.length) :
    dist (x++u) (y++v) = dist x y + dist u v := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [dist]
  | cons b x ih =>
    cases y with
    | nil => simp at l
    | cons c y => simp at l; simp [dist, ih y l, add_assoc]

theorem center_dist (x : W) (n : ℕ) (l : x.length = n) :
    dist x (List.replicate n false) = wt x := by
  subst n
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [List.replicate_succ, dist, wt, ih]

theorem packed {A B : Finset W} (ga : Good A) (gb : Good B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, 2 ≤ dist x y) :
    Good (A ∪ B) ∧ (A ∪ B).card = A.card + B.card ∧ cost (A ∪ B) = cost A + cost B := by
  have d : Disjoint A B := by
    intro T ha hb x hx
    have h := sep x (ha hx) x (hb hx)
    simp at h
  refine ⟨?_,card_union_of_disjoint d,sum_union d⟩
  intro x hx y hy ne
  rcases mem_union.mp hx with ax|bx <;> rcases mem_union.mp hy with ay|by'
  · exact ga _ ax _ ay ne
  · exact sep _ ax _ by'
  · rw [dist_symm]; exact sep _ ay _ bx
  · exact gb _ bx _ by' ne

theorem sing_good (x : W) : Good {x} := by simp [Good]
@[simp] theorem sing_cost (x : W) : cost {x} = x.length := by simp [cost]

def extended (U : Finset W) (b : Bool) := U.image fun x => x ++ [b,b]
def pairs (U : Finset W) := extended U false ∪ extended U true

theorem mem_pairs {U : Finset W} {y : W} :
    y ∈ pairs U ↔ ∃ x ∈ U, ∃ b : Bool, y = x ++ [b,b] := by
  simp [pairs, extended, Bool.exists_bool, eq_comm, exists_or, and_or_left]

theorem pairs_info {U : Finset W} {h : ℕ} (hu : U ⊆ cube h) (gu : Good U) :
    Good (pairs U) ∧ (pairs U).card = 2*U.card ∧ pairs U ⊆ cube (h+2) := by
  have ge (b : Bool) : Good (extended U b) := by
    intro x hx y hy ne
    obtain ⟨x, hx1, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy1, rfl⟩ := mem_image.mp hy
    rw [dist_app _ _ _ _ (((mem_cube ..).mp (hu hx1)).trans ((mem_cube ..).mp (hu hy1)).symm)]
    exact Nat.le_add_right_of_le (gu _ hx1 _ hy1 (by rintro rfl; contradiction))
  have ce (b) : (extended U b).card = U.card :=
    card_image_of_injective _ (by intro x y e; simpa using e)
  have sep : ∀ x ∈ extended U false, ∀ y ∈ extended U true, 2 ≤ dist x y := by
    intro x hx y hy
    obtain ⟨x, hx1, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy1, rfl⟩ := mem_image.mp hy
    rw [dist_app _ _ _ _ (((mem_cube ..).mp (hu hx1)).trans ((mem_cube ..).mp (hu hy1)).symm)]
    simp [dist]
  obtain ⟨g,e,_⟩ := packed (ge false) (ge true) sep
  refine ⟨g, by rw [pairs,e,ce,ce,two_mul], ?_⟩
  intro y hy
  obtain ⟨x,hx,b,rfl⟩ := mem_pairs.mp hy
  simp [(mem_cube ..).mp (hu hx)]

set_option maxHeartbeats 800000 in
theorem constructions (H : ℕ) :
    (∃ T : Finset W, Good T ∧ T.card = 2^H+(H+1) ∧ Two T ∧
      cost T = (H+1)*T.card + 4*(H+1)) ∧
    (∃ C : Finset W, Good C ∧ C.card = 2^H+(H+1) ∧
      cost C + 1 = (H+1)*C.card + 4*(H+1)) := by
  let h := H+1
  let O := parity h 1
  let U := level h 1
  let S := O \ U
  have ou : U ⊆ O := by intro x hx; simp [U,level] at hx; simp [O,parity,hx]
  have len {x : W} (hx : x ∈ O) := (mem_cube ..).mp (mem_filter.mp hx).1
  have go : Good O := by
    intro x hx y hy
    exact same_parity ((len hx).trans (len hy).symm)
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have so : S ⊆ O := sdiff_subset
  have gs : Good S := fun x hx y hy => go _ (so hx) _ (so hy)
  have sl : S ⊆ cube h := so.trans (filter_subset ..)
  have su (x) (hx : x ∈ S) (y) (hy : y ∈ U) : 2 ≤ dist x y :=
    go _ (so hx) _ (ou hy) (by rintro rfl; exact (mem_sdiff.mp hx).2 hy)
  have sep (u : W) (x) (hx : x ∈ S) (y) (hy : y ∈ U) : 2 ≤ dist x (y++u) := by
    have := dist_app x y [] u ((len (so hx)).trans (len (ou hy)).symm)
    simp [dist] at this
    rw [this]
    exact su x hx y hy
  have block (V : Finset W) (hv : V ⊆ U) :
      Good (S ∪ pairs V) ∧ (S ∪ pairs V).card = S.card + 2*V.card ∧
      cost (S ∪ pairs V) = h*S.card + (h+2)*(2*V.card) ∧ pairs V ⊆ cube (h+2) := by
    have vo := hv.trans ou
    obtain ⟨gp,ep,lp⟩ := pairs_info (show V ⊆ cube h from vo.trans (filter_subset ..))
      (fun x hx y hy => go _ (vo hx) _ (vo hy))
    obtain ⟨g,e,c⟩ := packed gs gp (by
      intro x hx y hy
      obtain ⟨z,hz,b,rfl⟩ := mem_pairs.mp hy
      exact sep _ _ hx _ (hv hz))
    rw [ep] at e
    rw [flat_cost sl,flat_cost lp,ep] at c
    exact ⟨g,e,c,lp⟩
  have uc : U.card = h := one_level h
  have sum : S.card + U.card = 2^H := (card_sdiff_add_card_eq_card ou).trans (half H)
  constructor
  · obtain ⟨g,e,c,l⟩ := block U (Subset.refl _)
    refine ⟨_,g,by omega,⟨h,h+2,?_⟩,?_⟩
    · intro x hx
      rcases mem_union.mp hx with s|p
      · exact Or.inl ((mem_cube ..).mp (sl s))
      · exact Or.inr ((mem_cube ..).mp (l p))
    · rw [c,e,uc]; change _ = h*_ + 4*h; ring
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  let V := U.erase u
  let z := List.replicate h false
  let mid := u ++ [false]
  let last := z ++ [true,false]
  have lu := len (ou hu)
  have lz : z.length = h := by simp [z]
  have dz (x : W) (hx : x ∈ O) : dist x z = wt x := center_dist x h (len hx)
  have du (x) (hx : x ∈ U) : dist x z = 1 := (dz _ (ou hx)).trans (mem_filter.mp hx).2
  have vm : V ⊆ U := erase_subset _ _
  obtain ⟨g,e,c,_⟩ := block V vm
  have mv : V.card + 1 = U.card := card_erase_add_one hu
  have sm : ∀ x ∈ S ∪ pairs V, ∀ y ∈ ({mid} : Finset W), 2 ≤ dist x y := by
    intro x hx y hy
    rw [mem_singleton] at hy
    subst y
    rcases mem_union.mp hx with s|p
    · exact sep _ _ s _ hu
    obtain ⟨w,hw,b,rfl⟩ := mem_pairs.mp p
    unfold mid
    rw [dist_app _ _ _ _ ((len (ou (vm hw))).trans lu.symm)]
    exact Nat.le_add_right_of_le (go _ (ou (vm hw)) _ (ou hu) (mem_erase.mp hw).1)
  obtain ⟨g1,e1,c1⟩ := packed g (sing_good mid) sm
  have sz : ∀ x ∈ (S ∪ pairs V) ∪ {mid}, ∀ y ∈ ({last} : Finset W), 2 ≤ dist x y := by
    intro x hx y hy
    rw [mem_singleton] at hy
    subst y
    unfold last
    rcases mem_union.mp hx with sp|m
    · rcases mem_union.mp sp with s|p
      · have no := (mem_sdiff.mp s).2
        have l := len (so s)
        have a : wt x ≠ 1 := fun t => no (mem_filter.mpr ⟨(mem_cube ..).mpr l,t⟩)
        have b := (mem_filter.mp (so s)).2
        have d := dist_app x z [] [true,false] (l.trans lz.symm)
        simp [dist, dz x (so s)] at d
        omega
      obtain ⟨w,hw,b,rfl⟩ := mem_pairs.mp p
      rw [dist_app _ _ _ _ ((len (ou (vm hw))).trans lz.symm),du w (vm hw)]
      cases b <;> decide
    rw [mem_singleton] at m
    rw [m]
    unfold mid
    rw [dist_app _ _ _ _ (lu.trans lz.symm),du u hu]
    decide
  obtain ⟨g2,e2,c2⟩ := packed g1 (sing_good last) sz
  refine ⟨_,g2,?_,?_⟩
  · rw [e2,e1,e,card_singleton,card_singleton]; omega
  · rw [c2,c1,c,e2,e1,e,card_singleton,card_singleton,sing_cost,sing_cost]
    simp only [mid,last,List.length_append,lu,lz,List.length_cons,List.length_nil]
    change _ = h*_ + 4*h
    rw [← uc,← mv]
    ring
#print axioms constructions

-- Uniform minimization after clearing the common denominator.
theorem separation (H : ℕ) (h : 6 ≤ H) :
    ∃ C T : Finset W, Good C ∧ Good T ∧ C.card = 2^H+(H+1) ∧ T.card = C.card ∧
      Two T ∧ cost C + 1 = cost T ∧ cost T = (H+1)*C.card + 4*(H+1) ∧
      ∀ R : Finset W, Good R → R.card = C.card → Two R → cost T ≤ cost R := by
  obtain ⟨⟨T,gt,nt,t,ct⟩,⟨C,gc,nc,cc⟩⟩ := constructions H
  rw [nt] at ct
  rw [nc] at cc
  refine ⟨C,T,gc,gt,nc,nt.trans nc.symm,t,cc.trans ct.symm,by rw [nc,ct],?_⟩
  intro R gr nr tr
  have lb := two_lower H h R gr (nr.trans nc) tr
  rw [ct, ← nc, ← nr]; exact lb

theorem example71 :
    ∃ C T : Finset W, Good C ∧ Good T ∧ C.card = 71 ∧ T.card = 71 ∧ Two T ∧
      cost C = 524 ∧ cost T = 525 ∧
      ∀ R : Finset W, Good R → R.card = 71 → Two R → 525 ≤ cost R := by
  obtain ⟨C,T,gc,gt,nc,nt,t,e,ct,lb⟩ := separation 6 (by decide)
  norm_num at nc
  rw [nc] at ct lb nt
  norm_num at ct
  rw [ct] at lb
  exact ⟨C,T,gc,gt,nc,nt,t,by omega,ct,lb⟩
#print axioms separation
#print axioms example71

def Optimal (N : ℕ) (C : Finset W) :=
  Good C ∧ C.card = N ∧ ∀ R : Finset W, Good R → R.card = N → cost C ≤ cost R

theorem need_three (H : ℕ) (h : 6 ≤ H) :
    (∃ C, Optimal (2^H+(H+1)) C) ∧
    (∀ C, Optimal (2^H+(H+1)) C → ¬ Two C) := by
  classical
  obtain ⟨C,T,gc,_,nc,_,_,e,_,lb⟩ := separation H h
  constructor
  · let p (l : ℕ) := ∃ A : Finset W, Good A ∧ A.card = 2^H+(H+1) ∧ cost A = l
    have ex : ∃ l, p l := ⟨_,C,gc,nc,rfl⟩
    obtain ⟨A,ga,na,ca⟩ := Nat.find_spec ex
    refine ⟨A,ga,na,?_⟩
    intro R gr nr
    rw [ca]
    exact Nat.find_min' ex ⟨R,gr,nr,rfl⟩
  · rintro R ⟨gr,nr,best⟩ tr
    have := (lb R gr (nr.trans nc.symm) tr).trans (best C gc nc)
    omega
#print axioms need_three
