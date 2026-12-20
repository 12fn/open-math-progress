import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/- Core two-party obstruction in UPB row coordinates. -/
open Finset
namespace Obstruction

variable {V : Type} [Fintype V] [DecidableEq V]

structure Long (m j : V → V) : Prop where
  mi : Function.Involutive m
  ji : Function.Involutive j
  mf : ∀ r, m r ≠ r
  jf : ∀ r, j r ≠ r
  dis : ∀ r, m r ≠ j r
  nc : ∃ r, m (j r) ≠ j (m r)

def Sparse (m : V → V) (A : V → V → ℂ) :=
  ∀ r s, s ≠ r → s ≠ m r → A r s = 0

def Comm (A B : V → V → ℂ) :=
  ∀ r s, (∑ u, A r u * B u s) = ∑ u, B r u * A u s

-- A second-party eigenray agrees on its row with a linear combination
-- of I and A, but the neighboring diagonal disagrees, unless A is split there.
def Aligned (m : V → V) (A B : V → V → ℂ) (r : V) :=
  A r (m r) = 0 ∨ ∃ a b : ℂ,
    B r r = a + b * A r r ∧ B r (m r) = b * A r (m r) ∧
    B (m r) (m r) ≠ a + b * A (m r) (m r)

variable {m j : V → V} {A B : V → V → ℂ}

lemma two_terms (r s : V) (hne : r ≠ s) (f : V → ℂ)
    (support : ∀ x, x ≠ r → x ≠ s → f x = 0) :
    ∑ x, f x = f r + f s := by
  rw [← Finset.sum_subset (subset_univ ({r,s} : Finset V))
    (fun x _ hx => support x (by simp_all) (by simp_all))]
  simp [hne]

lemma local_eq (l : Long m j) (ha : Sparse m A) (h : Comm A B) (r s : V) :
    A r r * B r s + A r (m r) * B (m r) s =
    B r s * A s s + B r (m s) * A (m s) s := by
  specialize h r s
  rw [two_terms r (m r) (l.mf r).symm _ (by
    intro u ur um
    simp [ha r u ur um]),
    two_terms s (m s) (l.mf s).symm _ (by
    intro u us um
    have aux : s ≠ m u := fun e => um (by rw [e,l.mi u])
    simp [ha u s us.symm aux])] at h
  exact h

lemma aligned_split (l : Long m j) (ha : Sparse m A) (h : Comm A B)
    {r : V} (e : Aligned m A B r) : A r (m r) = 0 := by
  rcases e with h0 | ⟨a,b,h1,h2,h3⟩
  · exact h0
  have k := local_eq l ha h r (m r)
  rw [l.mi r, h1, h2] at k
  have z : A r (m r) * (B (m r) (m r) - (a + b * A (m r) (m r))) = 0 := by
    linear_combination k
  exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr h3)

lemma link_split (l : Long m j) (ha : Sparse m A) (h : Comm A B)
    (hb : ∀ r s, s ≠ r → s ≠ m r → s ≠ j r → B r s = 0)
    {r : V} (nc : m (j r) ≠ j (m r)) (nz : B r (j r) ≠ 0) : A (m r) r = 0 := by
  have k := local_eq l ha h (m r) (j r)
  have h1 := hb (m r) (j r) (l.dis r).symm (by rw [l.mi r]; exact l.jf r)
    (fun e => l.mf r (l.ji.injective e.symm))
  have h2 := hb (m r) (m (j r)) (fun e => l.jf r (l.mi.injective e))
    (fun e => l.dis r (l.mi.injective e).symm) nc
  rw [l.mi r,h1,h2,zero_mul,mul_zero,zero_add,zero_mul,add_zero] at k
  exact (mul_eq_zero.mp k).resolve_right nz

theorem incompatible (l : Long m j) (ha : Sparse m A)
    (hb : ∀ r s, s ≠ r → s ≠ m r → s ≠ j r → B r s = 0)
    (rev : ∀ r, B r (j r) ≠ 0 → B (j r) r ≠ 0)
    (unique : ∀ r s, s ≠ r → s ≠ m r → A r (m r) = 0 → A s (m s) ≠ 0)
    (e : V → ℝ) (trace : ∀ r, e r + e (m r) = 2)
    (zero : ∀ r, B r (j r) = 0 → e r + e (j r) < 2 ∨
      (Aligned m A B r ∧ Aligned m A B (j r))) : ¬ Comm A B := by
  intro h
  let Good (r : V) := m (j r) ≠ j (m r)
  have mg (r : V) : Good r → Good (m r) := by
    intro g eq
    rw [l.mi r] at eq
    exact g (by rw [← eq,l.mi])
  have jg (r : V) : Good r → Good (j r) := by
    intro g eq
    rw [l.ji r] at eq
    exact g (by rw [eq,l.ji])
  have killed (r : V) (g : Good r) : B r (j r) = 0 := by
    by_contra nz
    have k := link_split l ha h hb g nz
    have rev' : B (j r) (j (j r)) ≠ 0 := by rw [l.ji r]; exact rev r nz
    have k' := link_split l ha h hb (jg r g) rev'
    apply unique (m r) (m (j r)) (fun z => l.jf r (l.mi.injective z))
      (fun z => l.dis r (l.mi.injective z).symm)
    · rw [l.mi r]; exact k
    · rw [l.mi (j r)]; exact k'
  have lower (r : V) (g : Good r) : e (j r) < e (m r) := by
    apply lt_of_add_lt_add_left (a := e r)
    rw [trace]
    rcases zero r (killed r g) with small | ⟨er,es⟩
    · exact small
    exact False.elim (unique r (j r) (l.jf r) (l.dis r).symm
      (aligned_split l ha h er) (aligned_split l ha h es))
  let w (r : V) := if m (j r) ≠ j (m r) then e r else 0
  have lt (r : V) (g : Good r) : w (j r) < w (m r) := by
    unfold w
    rw [if_pos (jg r g),if_pos (mg r g)]
    exact lower r g
  have strict : (∑ r, w (j r)) < ∑ r, w (m r) := by
    apply Finset.sum_lt_sum
    · intro r _
      by_cases g : Good r
      · exact (lt r g).le
      have nj : ¬ Good (j r) := fun e => g (by simpa [l.ji r] using jg _ e)
      have nm : ¬ Good (m r) := fun e => g (by simpa [l.mi r] using mg _ e)
      unfold w
      rw [if_neg nj, if_neg nm]
    obtain ⟨r,gr⟩ := l.nc
    exact ⟨r, mem_univ r, lt r gr⟩
  have sj : ∑ r, w (j r) = ∑ r, w r := Equiv.sum_comp (l.ji.toPerm _) w
  have sm : ∑ r, w (m r) = ∑ r, w r := Equiv.sum_comp (l.mi.toPerm _) w
  rw [sm, sj] at strict
  exact lt_irrefl _ strict

#print axioms incompatible
end Obstruction

namespace Qubit
open Obstruction Complex
open scoped ComplexConjugate
variable {V : Type} {m j : V → V}

/-- Coordinates in the two eigenvectors of the chosen local direction.
The matching rays are orthogonal and their squared coordinates are swapped. -/
structure Frame (m : V → V) where
  a : V → ℂ
  b : V → ℂ
  unit : ∀ r, normSq (a r) + normSq (b r) = 1
  swap : ∀ r, normSq (a (m r)) = normSq (b r)
  orth : ∀ r, conj (a r) * a (m r) + conj (b r) * b (m r) = 0
  other : ∀ r s, s ≠ m r → conj (a r) * a s + conj (b r) * b s ≠ 0

namespace Frame
variable (x : Frame m)

def P (r s : V) := conj (x.a r) * x.a s
def Q (r s : V) := conj (x.b r) * x.b s
def G (r s : V) := x.P r s + x.Q r s
def Z (r s : V) := x.P r s - x.Q r s
def E (t : ℝ) (r s : V) := x.G r s + (t : ℂ) * x.Z r s
def weight (t : ℝ) (r : V) : ℝ := 1 + t * (normSq (x.a r) - normSq (x.b r))

lemma Pd (r : V) : x.P r r = (normSq (x.a r) : ℂ) := by
  simp [P, mul_comm, Complex.mul_conj]
lemma Qd (r : V) : x.Q r r = (normSq (x.b r) : ℂ) := by
  simp [Q, mul_comm, Complex.mul_conj]

lemma Gd (r : V) : x.G r r = 1 := by
  rw [G,x.Pd,x.Qd,← Complex.ofReal_add,x.unit,Complex.ofReal_one]

lemma Esym (t : ℝ) (r s : V) : conj (x.E t r s) = x.E t s r := by
  simp [E,G,Z,P,Q,mul_comm]
lemma Zsym (r s : V) : conj (x.Z r s) = x.Z s r := by
  simp [Z,P,Q,mul_comm]

lemma Ediag (t : ℝ) (r : V) : x.E t r r = (x.weight t r : ℂ) := by
  rw [E,x.Gd,Z,x.Pd,x.Qd]
  simp [weight]

lemma trace (t : ℝ) (r : V) : x.weight t r + x.weight t (m r) = 2 := by
  unfold weight
  have h : normSq (x.b (m r)) = normSq (x.a r) := by
    linarith [x.unit r,x.unit (m r),x.swap r]
  rw [x.swap,h]
  ring

lemma trace_loss {t : ℝ} (ht : 0 ≤ t) {r s : V} (hne : s ≠ m r) (h : x.E t r s = 0) :
    x.weight t r + x.weight t s < 2 := by
  have nz : x.G r s ≠ 0 := x.other r s hne
  have tp : 0 < t := lt_of_le_of_ne ht (by
    intro hz
    rw [← hz] at h
    simp [E,nz] at h)
  have rel : ((↑(1+t : ℝ) : ℂ)) * x.P r s = -(↑(1-t : ℝ) : ℂ) * x.Q r s := by
    simp only [E,G,Z] at h
    push_cast
    linear_combination h
  have qnz : x.Q r s ≠ 0 := by
    intro eq
    rw [eq,mul_zero] at rel
    have z := (mul_eq_zero.mp rel).resolve_left
      (Complex.ofReal_ne_zero.mpr (show (1+t : ℝ) ≠ 0 by linarith))
    exact nz (by rw [G,z,eq,add_zero])
  have sq := congrArg normSq rel
  simp only [normSq_mul,normSq_neg,normSq_ofReal] at sq
  have less : normSq (x.P r s) < normSq (x.Q r s) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+t)*(1+t) by positivity)
    rw [sq]
    exact mul_lt_mul_of_pos_right (by linarith) (normSq_pos.mpr qnz)
  simp only [P,Q,normSq_mul,normSq_conj] at less
  have br : normSq (x.b r) = 1 - normSq (x.a r) := by linarith [x.unit r]
  have bs : normSq (x.b s) = 1 - normSq (x.a s) := by linarith [x.unit s]
  rw [br,bs] at less
  have bound : normSq (x.a r) + normSq (x.a s) < 1 := by nlinarith
  unfold weight
  rw [br,bs]
  linarith [mul_lt_mul_of_pos_left bound tp]

lemma split (r : V) (h : x.Z r (m r) = 0) : x.a r = 0 ∨ x.b r = 0 := by
  have hz : x.P r (m r) = 0 := by
    have g : x.P r (m r) + x.Q r (m r) = 0 := x.orth r
    unfold Z at h
    linear_combination (g + h) / 2
  rcases mul_eq_zero.mp hz with ha | ha
  · left; simpa using ha
  · right; exact normSq_eq_zero.mp (by rw [← x.swap,ha,normSq_zero])

lemma no_repeat (mi : Function.Involutive m) (r s : V) (ne : s ≠ r) :
    (x.a r = 0 → x.a s ≠ 0) ∧ (x.b r = 0 → x.b s ≠ 0) := by
  have h := x.other (m r) s (by rwa [mi r])
  constructor
  · intro ar as'
    have z : x.b (m r) = 0 := normSq_eq_zero.mp (by
      have u := x.unit r
      rw [ar,normSq_zero] at u
      linarith [x.unit (m r),x.swap r])
    simp [as',z] at h
  · intro br bs
    have z : x.a (m r) = 0 := normSq_eq_zero.mp (by rw [x.swap,br,normSq_zero])
    simp [bs,z] at h


lemma eigensign (mi : Function.Involutive m) (r : V) (h : x.Z r (m r) = 0) :
    ∃ c : ℂ, (∀ v, x.Z r v = c * x.G r v) ∧ (∀ s, s ≠ r → x.Z s s ≠ c) := by
  rcases x.split r h with ha | hb
  · refine ⟨-1, fun v => by simp [Z,G,P,ha], ?_⟩
    intro s ne eq
    have z : x.P s s = 0 := by
      have g := x.Gd s
      unfold G at g
      unfold Z at eq
      linear_combination (g + eq) / 2
    rw [x.Pd] at z
    exact (x.no_repeat mi r s ne).1 ha (normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp z))
  · refine ⟨1, fun v => by simp [Z,G,Q,hb], ?_⟩
    intro s ne eq
    have z : x.Q s s = 0 := by
      have g := x.Gd s
      unfold G at g
      unfold Z at eq
      linear_combination (g - eq) / 2
    rw [x.Qd] at z
    exact (x.no_repeat mi r s ne).2 hb (normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp z))

lemma Epos {t : ℝ} (ht : 0 ≤ t) (top : t ≤ 1) (r : V) (nz : x.Z r (m r) ≠ 0) :
    x.E t (m r) (m r) ≠ 0 := by
  have b : x.b r ≠ 0 := by
    intro eq
    have a : x.a (m r) = 0 := normSq_eq_zero.mp (by rw [x.swap,eq,normSq_zero])
    exact nz (by simp [Z,P,Q,a,eq])
  rw [Ediag, Complex.ofReal_ne_zero]
  have p := normSq_pos.mpr b
  have u := x.unit (m r)
  rw [x.swap] at u
  have bound : 0 < x.weight t (m r) := by
    unfold weight
    rw [x.swap]
    nlinarith [mul_nonneg (sub_nonneg.mpr top) (normSq_nonneg (x.b (m r))),
      mul_nonneg ht p.le]
  exact bound.ne'

lemma unique_split (mi : Function.Involutive m) (r s : V) (ne : s ≠ r) (nm : s ≠ m r)
    (h : x.Z r (m r) = 0) : x.Z s (m s) ≠ 0 := by
  intro h'
  have nr := x.no_repeat mi r s ne
  have ns := x.no_repeat mi (m r) s nm
  rcases x.split r h with ha | hb
  · have z : x.b (m r) = 0 := normSq_eq_zero.mp (by
      have u := x.unit r
      rw [ha,normSq_zero] at u
      linarith [x.unit (m r),x.swap r])
    exact ns.2 z ((x.split s h').resolve_left (nr.1 ha))
  · have z : x.a (m r) = 0 := normSq_eq_zero.mp (by rw [x.swap,hb,normSq_zero])
    exact ns.1 z ((x.split s h').resolve_right (nr.2 hb))
end Frame

/-- Product of all overlap factors outside the two chosen columns. -/
structure Rest (m j : V → V) where
  h : V → V → ℂ
  diag : ∀ r, h r r = 1
  symm : ∀ r s, conj (h r s) = h s r
  first : ∀ r, h r (m r) ≠ 0
  second : ∀ r, h r (j r) ≠ 0
  vanish : ∀ r s, s ≠ r → s ≠ m r → s ≠ j r → h r s = 0

variable (x : Frame m) (y : Frame j) (u : Rest m j) (t : ℝ)

def A (r s : V) := x.Z r s * y.G r s * u.h r s
def B (r s : V) := x.E t r s * y.Z r s * u.h r s

variable (l : Long m j)

include l in
lemma splitA (r : V) : A x y u r (m r) = 0 ↔ x.Z r (m r) = 0 := by
  have g : y.G r (m r) ≠ 0 := y.other r _ (l.dis r)
  simp [A,g,u.first]

include l in
lemma second_align (ht : 0 ≤ t) (top : t ≤ 1) (r : V) (z : y.Z r (j r) = 0) :
    Aligned m (A x y u) (B x y u t) r := by
  by_cases nr : x.Z r (m r) = 0
  · exact Or.inl ((splitA x y u l r).mpr nr)
  obtain ⟨c,eq,ne⟩ := y.eigensign l.ji r z
  right
  refine ⟨c,c*t,?_,?_,?_⟩
  · simp only [A,B,Frame.E,eq,x.Gd,y.Gd,u.diag]
    ring
  · have g : x.G r (m r) = 0 := x.orth r
    simp only [A,B,Frame.E,eq,g]
    ring
  · intro bad
    have neq := ne (m r) (l.mf r)
    have kill : x.E t (m r) (m r) * (y.Z (m r) (m r) - c) = 0 := by
      simp only [A,B,Frame.E,x.Gd,y.Gd,u.diag] at bad
      rw [Frame.E,x.Gd]
      linear_combination bad
    exact (sub_ne_zero.mpr neq) ((mul_eq_zero.mp kill).resolve_left (x.Epos ht top r nr))

include l in
theorem long_cycle [Fintype V] [DecidableEq V] (ht : 0 ≤ t) (top : t ≤ 1) :
    ¬ Comm (A x y u) (B x y u t) := by
  have rev (r s : V) : conj (B x y u t r s) = B x y u t s r := by
    simp only [B,map_mul,x.Esym,y.Zsym,u.symm]
  refine incompatible l ?_ ?_ ?_ ?_ (x.weight t) (x.trace t) ?_
  · intro r s ne nm
    by_cases h : s = j r
    · have g : y.G r (j r) = 0 := y.orth r
      simp [A,h,g]
    · simp [A,u.vanish r s ne nm h]
  · intro r s ne nm nj
    simp [B,u.vanish r s ne nm nj]
  · intro r nz eq
    apply nz
    rw [← rev,eq,map_zero]
  · intro r s ne nm
    rw [splitA x y u l, Ne, splitA x y u l]
    exact x.unique_split l.mi r s ne nm
  · intro r z
    have kill := (mul_eq_zero.mp z).resolve_right (u.second r)
    rcases mul_eq_zero.mp kill with he | hy
    · exact Or.inl (x.trace_loss ht (l.dis r).symm he)
    · right
      refine ⟨second_align x y u t l ht top r hy, second_align x y u t l ht top (j r) ?_⟩
      rw [l.ji r,← y.Zsym,hy,map_zero]

#print axioms long_cycle
end Qubit
