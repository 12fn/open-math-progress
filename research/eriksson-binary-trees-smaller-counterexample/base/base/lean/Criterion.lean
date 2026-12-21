import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A monomial is a multiset of letters (transition column, weight). -/
namespace Seven

abbrev V := ℤ × ℤ × ℤ × ℤ
abbrev L := V × ℤ
abbrev M := Multiset L

def within (s : M) (A : List L) : Prop := ∀ x ∈ s, x ∈ A
def image (s : M) : V := (s.map Prod.fst).sum
def weight (s : M) : ℤ := (s.map Prod.snd).sum

@[simp] theorem image_add (s t : M) : image (s+t) = image s + image t := by
  simp [image]
@[simp] theorem weight_add (s t : M) : weight (s+t) = weight s + weight t := by
  simp [weight]
@[simp] theorem image_cons (x : L) (s : M) : image (x ::ₘ s) = x.1 + image s := by
  simp [image]
@[simp] theorem weight_cons (x : L) (s : M) : weight (x ::ₘ s) = x.2 + weight s := by
  simp [weight]

def dot (a b : V) : ℤ :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2.1*b.2.2.1 + a.2.2.2*b.2.2.2
theorem dot_add (a b c : V) : dot a (b+c) = dot a b + dot a c := by
  simp [dot]
  ring

structure Plane where
  h : V
  scale : ℤ

def cost (p : Plane) (s : M) : ℤ := dot p.h (image s) + p.scale * weight s
def price (p : Plane) (x : L) : ℤ := dot p.h x.1 + p.scale * x.2
@[simp] theorem cost_add (p : Plane) (s t : M) : cost p (s+t) = cost p s + cost p t := by
  simp only [cost, image_add, weight_add, dot_add]
  ring
@[simp] theorem cost_cons (p : Plane) (x : L) (s : M) :
    cost p (x ::ₘ s) = price p x + cost p s := by
  simp only [cost, image_cons, weight_cons, dot_add, price]
  ring
@[simp] theorem cost_zero (p : Plane) : cost p 0 = 0 := by
  simp [cost, image, weight, dot]

theorem free_zero {p : Plane} {s : M} (h : ∀ x ∈ s, price p x = 0) : cost p s = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.forall_mem_cons] at h
    rw [cost_cons, h.1, ih h.2, add_zero]

theorem nonneg {p : Plane} {s : M} (h : ∀ x ∈ s, 0 < price p x) : 0 ≤ cost p s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.forall_mem_cons] at h
    rw [cost_cons]
    exact add_nonneg h.1.le (ih h.2)

def total : List L → V
  | [] => (0,0,0,0)
  | x::xs => x.1 + total xs

theorem total_eq (l : List L) : total l = image ↑l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (congrArg (a.1 + ·) ih).trans (image_cons a ↑l).symm

structure Cut where
  row : V
  modulus : ℤ

def congruent (cuts : List Cut) (a b : V) : Bool :=
  cuts.all fun c => (dot c.row a - dot c.row b) % c.modulus == 0

theorem annihilate {c : Cut} {s : M} (h : ∀ x ∈ s, c.modulus ∣ dot c.row x.1) :
    c.modulus ∣ dot c.row (image s) := by
  induction s using Multiset.induction_on with
  | empty => simp [dot, image]
  | cons x s ih =>
    simp only [Multiset.forall_mem_cons] at h
    rw [image_cons, dot_add]
    exact Int.dvd_add h.1 (ih h.2)

-- Count a single letter using a linear form on the free face.
theorem recover {a : V} {x : L} {s : M} (h : ∀ y ∈ s, y ≠ x → dot a y.1 = 0) :
    dot a (image s) = (s.count x : ℤ) * dot a x.1 := by
  induction s using Multiset.induction_on with
  | empty => simp [image, dot]
  | cons y s ih =>
    simp only [Multiset.forall_mem_cons] at h
    rw [image_cons, dot_add, ih h.2, Multiset.count_cons]
    by_cases e : y = x
    · subst y
      simp
      ring
    · simp [Ne.symm e, h.1 e]

def independent (F : List L) (cuts : List Cut) : Bool :=
  F.all fun x => cuts.any fun c =>
    (dot c.row x.1 != 0) && F.all fun y => (y == x) || (dot c.row y.1 == 0)

theorem inj_free {F : List L} {cuts : List Cut} {s t : M}
    (check : independent F cuts = true) (hs : within s F) (ht : within t F)
    (e : image s = image t) : s = t := by
  apply Multiset.ext.mpr
  intro x
  by_cases hx : x ∈ F
  · simp only [independent, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at check
    obtain ⟨c, _, h, hh⟩ := check x hx
    have g := recover (a:=c.row) (x:=x) (s:=s) fun y hy ne => (hh y (hs y hy)).resolve_left ne
    have k := recover (a:=c.row) (x:=x) (s:=t) fun y hy ne => (hh y (ht y hy)).resolve_left ne
    rw [e, k] at g
    exact Int.ofNat_inj.mp (mul_right_cancel₀ h g.symm)
  · rw [Multiset.count_eq_zero_of_notMem (fun h => hx (hs x h)),
        Multiset.count_eq_zero_of_notMem (fun h => hx (ht x h))]

/-- Branch on using no copies of x or taking one and allowing more.
A fuel exhaustion is never accepted. -/
def scan (p : Plane) (cuts : List Cut) (B : List L) :
    ℕ → List L → ℤ → List L → Bool
  | 0, _, _, _ => false
  | _+1, [], _, ys => (ys == B) || !(congruent cuts (total ys) (total B))
  | n+1, x::xs, d, ys =>
    scan p cuts B n xs d ys &&
    (decide (d < price p x) || scan p cuts B n (x::xs) (d-price p x) (x::ys))

theorem scan_sound {p : Plane} {cuts : List Cut} {B : List L} {fuel : ℕ}
    {xs ys : List L} {d : ℤ} {s : M}
    (ok : scan p cuts B fuel xs d ys = true)
    (hs : within s xs) (hpos : ∀ x ∈ s, 0 < price p x) (bd : cost p s ≤ d)
    (hm : congruent cuts (image (s + ↑ys)) (image ↑B) = true) :
    s + ↑ys = (↑B : M) := by
  induction fuel generalizing xs ys d s with
  | zero => simp [scan] at ok
  | succ n ih =>
    cases xs with
    | nil =>
      have z : s = 0 := by
        by_contra ne
        obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero ne
        simpa using hs x hx
      rw [z, zero_add] at hm ⊢
      simp [scan, total_eq, hm] at ok
      rw [ok]
    | cons x xs =>
      simp only [scan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
      by_cases hx : x ∈ s
      · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
        rw [cost_cons] at bd
        simp only [Multiset.forall_mem_cons] at hpos
        have hn := nonneg hpos.2
        have eq : x ::ₘ t + ↑ys = t + (↑(x::ys) : M) :=
          (Multiset.cons_add x t ↑ys).trans (Multiset.add_cons x t ↑ys).symm
        rw [eq] at hm ⊢
        exact ih (ok.2.resolve_left (by omega))
          (fun y hy => hs y (Multiset.mem_cons_of_mem hy)) hpos.2 (by omega) hm
      · refine ih ok.1 ?_ hpos bd hm
        intro y hy
        exact (List.mem_cons.mp (hs y hy)).resolve_left (fun e => hx (e ▸ hy))

structure Chart where
  free : List L
  bounded : List L
  plane : Plane
  cuts : List Cut

def budget (p : Plane) : List L → ℤ
  | [] => 0
  | x::xs => price p x + budget p xs

theorem budget_eq (p : Plane) (l : List L) : budget p l = cost p ↑l := by
  induction l with
  | nil => exact (cost_zero _).symm
  | cons a l ih => exact (congrArg (price p a + ·) ih).trans (cost_cons p a ↑l).symm

def candidates (A : List L) (p : Plane) (d : ℤ) : List L :=
  A.filter fun x => decide (0 < price p x ∧ price p x ≤ d)

def valid (A : List L) (c : Chart) : Bool :=
  let p := c.plane
  let d := budget p c.bounded
  decide (0 < p.scale) &&
  (c.free.all fun x => price p x == 0) &&
  (A.all fun x => decide (x ∈ c.free ∨ 0 < price p x)) &&
  independent c.free c.cuts &&
  (c.cuts.all fun k => c.free.all fun x => dot k.row x.1 % k.modulus == 0) &&
  scan p c.cuts c.bounded 120 (candidates A p d) d []

/-- The entire squarefree bounded product, times any free monomial,
has no distinct competitor of equal or smaller weight. -/
theorem chart_full {A : List L} {c : Chart} {s t : M}
    (ok : valid A c = true) (hs : within s c.free) (ht : within t A)
    (e : image t = image (s + ↑c.bounded)) (le : weight t ≤ weight (s + ↑c.bounded)) :
    t = s + ↑c.bounded := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    budget_eq] at ok
  obtain ⟨⟨⟨⟨⟨hscale,hzero⟩,hpos⟩,hind⟩,hcut⟩,hscan⟩ := ok
  let u := t.filter (· ∈ c.free)
  let v := t.filter (fun x => x ∉ c.free)
  have decomp : u + v = t := Multiset.filter_add_not (· ∈ c.free) t
  have hu : within u c.free := fun _ h => (Multiset.mem_filter.mp h).2
  have hv : ∀ x ∈ v, 0 < price c.plane x := by
    intro x hx
    obtain ⟨h,k⟩ := Multiset.mem_filter.mp hx
    exact (hpos x (ht x h)).resolve_left k
  have step : cost c.plane t ≤ cost c.plane (s + ↑c.bounded) := by
    unfold cost
    rw [e]
    exact add_le_add_right (mul_le_mul_of_nonneg_left le hscale.le) _
  have zu := free_zero (p:=c.plane) (s:=u) fun x hx => hzero x (hu x hx)
  have zs := free_zero (p:=c.plane) (s:=s) fun x hx => hzero x (hs x hx)
  rw [← decomp, cost_add, cost_add, zu, zs, zero_add, zero_add] at step
  have va : within v (candidates A c.plane (cost c.plane ↑c.bounded)) := by
    intro x hx
    refine List.mem_filter.mpr ⟨ht x (Multiset.mem_filter.mp hx).1,
      decide_eq_true ⟨hv x hx, ?_⟩⟩
    obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem hx
    have hrn : 0 ≤ cost c.plane r :=
      nonneg fun y hy => hv y (hr.symm ▸ Multiset.mem_cons_of_mem hy)
    rw [hr, cost_cons] at step
    omega
  rw [← decomp, image_add, image_add] at e
  have eqv : v = ↑c.bounded := by
    have q : v + (↑([] : List L) : M) = ↑c.bounded := by
      refine scan_sound hscan va hv step ?_
      simp only [Multiset.coe_nil, add_zero, congruent, List.all_eq_true, beq_iff_eq]
      intro k hk
      have z := congrArg (dot k.row) e
      simp only [dot_add] at z
      have z1 := annihilate (c:=k) (s:=s) fun x hx =>
        Int.dvd_iff_emod_eq_zero.mpr (hcut k hk x (hs x hx))
      have z2 := annihilate (c:=k) (s:=u) fun x hx =>
        Int.dvd_iff_emod_eq_zero.mpr (hcut k hk x (hu x hx))
      rw [show dot k.row (image v) - dot k.row (image ↑c.bounded) =
        dot k.row (image s) - dot k.row (image u) by omega]
      exact Int.emod_eq_zero_of_dvd (Int.dvd_sub z1 z2)
    simpa using q
  rw [eqv] at e
  have equ := inj_free hind hu hs (add_right_cancel e)
  rw [← decomp, equ, eqv]

def Minimum (A : List L) (s : M) : Prop :=
  ∀ t : M, within t A → image t = image s → weight t ≤ weight s → t = s

/-- Extend both sides by the same missing bounded factors. -/
theorem chart_min {A : List L} {c : Chart} {s b : M}
    (ok : valid A c = true) (hc : ∀ x ∈ c.bounded, x ∈ A)
    (hs : within s c.free) (hb : b ≤ (↑c.bounded : M)) :
    Minimum A (s+b) := by
  obtain ⟨r,hr⟩ := Multiset.le_iff_exists_add.mp hb
  intro t ht e le
  have htr : within (t+r) A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h|h
    · exact ht x h
    · exact hc x (Multiset.mem_coe.mp (by rw [hr]; exact Multiset.mem_add.mpr (.inr h)))
  have q := chart_full ok hs htr (by rw [hr, ← add_assoc, image_add, e, image_add (s+b)])
    (by rw [hr, ← add_assoc, weight_add, weight_add (s+b)]; exact add_le_add_left le _)
  rw [hr, ← add_assoc] at q
  exact add_right_cancel q

end Seven
