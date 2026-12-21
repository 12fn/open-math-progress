import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## Basic -/

namespace Cyclic
open Finset
variable {v : ℕ}

/-- Clockwise steps in the cyclic group of positions. -/
def steps (s i : Fin v) : ℕ := (i-s).val

def dist (i j : Fin v) := min (steps i j) (v - steps i j)

lemma steps_cases (i j : Fin v) : steps i j =
    if i.val ≤ j.val then j.val-i.val else v-i.val+j.val := by
  unfold steps
  split
  · exact Fin.sub_val_of_le (by omega)
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]

lemma steps_self (i : Fin v) : steps i i = 0 := by simp [steps_cases]

lemma dist_pos (i j : Fin v) (h : i ≠ j) : 0 < dist i j := by
  unfold dist
  rw [steps_cases]
  split <;> omega

lemma triangle (i j k : Fin v) : dist i k ≤ dist i j + dist j k := by
  unfold dist
  simp only [steps_cases]
  split_ifs <;> omega

lemma symm (i j : Fin v) : dist i j = dist j i := by
  unfold dist
  simp only [steps_cases]
  split_ifs <;> omega

structure STS (V : Type*) where
  blocks : Set (Set V)
  triple : ∀ b ∈ blocks, ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ b = {x, y, z}
  pair : ∀ x y : V, x ≠ y → ∃! b, b ∈ blocks ∧ x ∈ b ∧ y ∈ b

variable {V : Type*}

/-- The bijection sends each point to its position. -/
def Good (D : STS V) (e : V ≃ (Fin v)) (k : ℕ) : Prop :=
  ∀ s : (Fin v), ∀ b ∈ D.blocks, ¬ ∀ x ∈ b, steps s (e x) < k

end Cyclic

/-! ## Upper -/

namespace Cyclic
open Finset
variable {v : ℕ}

/-- C and B are written using D = C/2 = 2 M - 4 t. -/
def D (t M : ℕ) : ℤ := 2*(M:ℤ) - 4*t
def B (t M : ℕ) : ℤ := 4*(M:ℤ) - 2*t

def wt (t M K i : ℕ) : ℤ :=
  if i < K then max (-2 * D t M) (6*(i:ℤ) - B t M)
  else max (D t M) (2 * B t M - 6*(i:ℤ))

lemma arithmetic (f : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) (u c : ℤ)
    (he : ∀ i, a ≤ i → i < b → f i = 6*u*((i:ℤ)+1) + c) :
    (∑ i ∈ range b, f i) - (∑ i ∈ range a, f i) =
      ((b:ℤ)-a)*(3*u*((a:ℤ)+b+1) + c) := by
  let F (i : ℕ) := (i:ℤ)*(3*u*((i:ℤ)+1)+c)
  rw [← sum_Ico_eq_sub f h]
  calc
    _ = ∑ i ∈ Ico a b, (F (i+1) - F i) := by
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
      rw [he i h₁ h₂]
      simp only [F,Nat.cast_add,Nat.cast_one]
      ring
    _ = _ := by rw [sum_Ico_sub (f := F) h]; unfold F; ring

def totalFormula (t M K : ℤ) :=
  (K-1-t)*(3*(t+K)-(4*M-2*t)) + (M-K+1)*(2*(4*M-2*t)-3*(K+M))

theorem halfSum (t M K H : ℕ) (h₁ : t < K) (h₂ : K ≤ M) (h₃ : H = M+2*t) :
    (∑ i ∈ range H, wt t M K (i+1)) = totalFormula t M K := by
  let f := fun i => wt t M K (i+1)
  have a := arithmetic f (Nat.zero_le t) 0 (-2 * D t M) (by
    intro i _ hi
    simp only [f, wt, D, B, if_pos (show i+1 < K by omega)]
    omega)
  have b := arithmetic f (show t ≤ K-1 by omega) 1 (-B t M) (by
    intro i lo hi
    simp only [f, wt, D, B, if_pos (show i+1 < K by omega)]
    omega)
  have c := arithmetic f (show K-1 ≤ M by omega) (-1) (2*B t M) (by
    intro i lo hi
    simp only [f, wt, D, B, if_neg (show ¬i+1 < K by omega)]
    omega)
  have d := arithmetic f (show M ≤ H by omega) 0 (D t M) (by
    intro i lo _
    simp only [f, wt, D, B, if_neg (show ¬i+1 < K by omega)]
    omega)
  simp only [range_zero, sum_empty, Nat.cast_zero, sub_zero] at a
  rw [Nat.cast_sub (show 1 ≤ K by omega),Nat.cast_one] at b c
  change (∑ i ∈ range H, f i) = _
  unfold totalFormula
  unfold D at a d
  unfold B at b c
  subst H
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at d
  linarith only [a,b,c,d]

theorem negative (v : ℕ) (hv : 37 ≤ v) (adm : v%6=1 ∨ v%6=3) :
    let t := v/18
    let H := v/2
    let M := H-2*t
    let K := (5*v+19)/18+1
    (∑ i ∈ range H, wt t M K (i+1)) < 0 := by
  intro t H M K
  rw [halfSum _ _ _ _ (by unfold K t; omega) (by unfold K M H t; omega)
    (by unfold M H t; omega)]
  have ht : 2 ≤ (t:ℤ) := by unfold t; omega
  have cases : v%18=1 ∨ v%18=3 ∨ v%18=7 ∨ v%18=9 ∨ v%18=13 ∨ v%18=15 := by omega
  unfold totalFormula
  rcases cases with h|h|h|h|h|h
  all_goals
    have hm : (M:ℤ) = 7*t + ((v%18)/2:ℕ) := by unfold M H t; omega
    have hk : (K:ℤ) = 5*t + ((5*(v%18)+19)/18+1:ℕ) := by unfold K t; omega
    rw [hm,hk,h]
    norm_num
    linarith

lemma window (i j k : Fin v) (K : ℕ) (hk : 3*K ≤ v)
    (a : dist i j < K) (b : dist j k < K) (c : dist k i < K) :
    ∃ s, steps s i < K ∧ steps s j < K ∧ steps s k < K := by
  by_contra! bad
  have hi := bad i
  have hj := bad j
  have hl := bad k
  simp only [dist,steps_cases,le_refl,if_true,Nat.sub_self] at a b c hi hj hl
  split_ifs at * <;> omega

lemma localScore {t M K a b c : ℕ} (h : 2*t ≤ M)
    (ha : a ≤ b+c) (hb : b ≤ c+a) (hc : c ≤ a+b)
    (hK : K ≤ a ∨ K ≤ b ∨ K ≤ c) :
    0 ≤ wt t M K a + wt t M K b + wt t M K c := by
  unfold wt D B
  split_ifs <;> omega

def score (t M K i : ℕ) : ℤ := if i = 0 then 0 else wt t M K i

def w (t M K : ℕ) (p : Fin v × Fin v) := score t M K (dist p.1 p.2)

lemma score_self (t M K : ℕ) (i : Fin v) : w t M K (i,i) = 0 := by
  simp [w,score,dist,steps_self]

lemma rowSum (t M K H : ℕ) (hv : v = H+H+1) (i : Fin v) :
    (∑ j : Fin v, w t M K (i,j)) = 2 * (∑ d ∈ range H, wt t M K (d+1)) := by
  let : NeZero v := ⟨by omega⟩
  let f (d : ℕ) := score t M K (min d (v-d))
  change (∑ j : Fin v, f ((Equiv.subRight i) j).val) = _
  rw [Equiv.sum_comp (Equiv.subRight i) (fun j => f j.val), Fin.sum_univ_eq_sum_range]
  conv_lhs => arg 1; rw [hv]
  rw [sum_range_succ', sum_range_add]
  have fst : (∑ d ∈ range H, f (d+1)) = (∑ d ∈ range H, wt t M K (d+1)) := by
    refine sum_congr rfl fun d hd => ?_
    have := mem_range.mp hd
    unfold f score
    rw [min_eq_left (show d+1 ≤ v-(d+1) by omega), if_neg (by omega)]
  have snd : (∑ d ∈ range H, f (H+d+1)) = (∑ d ∈ range H, wt t M K (d+1)) := by
    rw [← sum_range_reflect (fun d => wt t M K (d+1)) H]
    refine sum_congr rfl fun d hd => ?_
    have := mem_range.mp hd
    unfold f score
    rw [show min (H+d+1) (v-(H+d+1)) = H-1-d+1 by omega, if_neg (by omega)]
  rw [fst, snd, show f 0 = 0 by simp [f,score], add_zero, two_mul]

/- The block rotation argument is adapted from base/lean/Main.lean. -/
variable {V : Type*} (D : STS V)

/-- Complete a pair to its block, with constant triples on the diagonal. -/
def Completes (x y z : V) : Prop :=
  (x = y ∧ y = z) ∨
  (x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ {x,y,z} ∈ D.blocks)

theorem rotate {x y z : V} (h : Completes D x y z) : Completes D y z x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨h2, h3, h1, ?_⟩
    rw [Set.pair_comm z x, Set.insert_comm y x]
    exact h4

theorem completion_exists (x y : V) : ∃ z, Completes D x y z := by
  by_cases h : x = y
  · exact ⟨y, Or.inl ⟨h, rfl⟩⟩
  obtain ⟨b, ⟨hb,hx,hy⟩, _⟩ := D.pair x y h
  obtain ⟨u,v,t,huv,hvt,htu,rfl⟩ := D.triple b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  have hz : ∃ z : V, (z = u ∨ z = v ∨ z = t) ∧ y ≠ z ∧ z ≠ x := by
    by_contra hn
    have hn' := not_exists.mp hn
    have := hn' u
    have := hn' v
    have := hn' t
    grind
  obtain ⟨z, hz, hyz, hzx⟩ := hz
  refine ⟨z, Or.inr ⟨h,hyz,hzx,?_⟩⟩
  have he : ({x,y,z} : Set V) = {u,v,t} := by
    apply Set.ext
    intro a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  rwa [he]

theorem completion_unique {x y z t : V} (h : Completes D x y z)
    (h' : Completes D x y t) : z = t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hxy,hyz,hzx,hb⟩
  · rcases h' with ⟨_,e⟩ | ⟨hn,_⟩
    · exact e
    · exact (hn rfl).elim
  rcases h' with ⟨e,_⟩ | ⟨_,_,_,hc⟩
  · exact (hxy e).elim
  have he : ({x,y,z} : Set V) = {x,y,t} :=
    (D.pair x y hxy).unique ⟨hb, by simp, by simp⟩ ⟨hc, by simp, by simp⟩
  have hz : z ∈ ({x,y,t} : Set V) := he ▸ (by simp : z ∈ ({x,y,z} : Set V))
  simpa [hzx,hyz.symm] using hz

variable (e : V ≃ (Fin v))

noncomputable def third (i j : (Fin v)) : (Fin v) :=
  e (Classical.choose (completion_exists D (e.symm i) (e.symm j)))

theorem third_spec (i j : (Fin v)) :
    Completes D (e.symm i) (e.symm j) (e.symm (third D e i j)) := by
  rw [third, Equiv.symm_apply_apply]
  exact Classical.choose_spec (completion_exists D (e.symm i) (e.symm j))

theorem rotate_once (i j : (Fin v)) : third D e j (third D e i j) = i :=
  e.symm.injective (completion_unique D (third_spec D e _ _) (rotate D (third_spec D e i j)))

theorem rotate_twice (i j : (Fin v)) : third D e (third D e i j) i = j :=
  e.symm.injective (completion_unique D (third_spec D e _ _)
    (rotate D (rotate D (third_spec D e i j))))

/-- Advance along an oriented block. Reversing this move uses the same third point. -/
noncomputable def turn : ((Fin v) × (Fin v)) ≃ ((Fin v) × (Fin v)) where
  toFun p := (p.2, third D e p.1 p.2)
  invFun p := (third D e p.1 p.2, p.1)
  left_inv := by rintro ⟨i,j⟩; exact Prod.ext (rotate_once D e i j) rfl
  right_inv := by rintro ⟨i,j⟩; exact Prod.ext rfl (rotate_twice D e i j)

theorem upper (hv : 37 ≤ v) (adm : v%6=1 ∨ v%6=3) {k : ℕ}
    (good : Good D e k) : k ≤ (5*v+19)/18 := by
  by_contra! large
  let K := (5*v+19)/18+1
  let t := v/18
  let H := v/2
  let M := H-2*t
  have per_pair (p : Fin v × Fin v) :
      0 ≤ w t M K p + w t M K (turn D e p) + w t M K ((turn D e).symm p) := by
    obtain ⟨i,j⟩ := p
    let l := third D e i j
    change 0 ≤ w t M K (i,j) + w t M K (j,l) + w t M K (l,i)
    rcases third_spec D e i j with ⟨h,h'⟩ | ⟨hij,hjl,hli,hb⟩
    · have h₁ := e.symm.injective h
      have h₂ : j = l := e.symm.injective h'
      rw [← h₂, h₁]
      simp [score_self]
    · have a := dist_pos i j (fun h => hij (congrArg e.symm h))
      have b := dist_pos j l (fun h => hjl (congrArg e.symm h))
      have c := dist_pos l i (fun h => hli (congrArg e.symm h))
      simp only [w,score,if_neg (Nat.ne_of_gt a),if_neg (Nat.ne_of_gt b),if_neg (Nat.ne_of_gt c)]
      apply localScore (by unfold M H t; omega)
      · rw [symm i j]; exact triangle j l i
      · rw [symm j l]; exact triangle l i j
      · rw [symm l i]; exact triangle i j l
      by_contra! small
      obtain ⟨s,hi,hj,hl⟩ := window i j l K (by unfold K; omega)
        small.1 small.2.1 small.2.2
      apply good s _ hb
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      apply lt_of_lt_of_le _ (show K ≤ k by unfold K; omega)
      rcases hx with rfl | rfl | rfl
      · rwa [Equiv.apply_symm_apply]
      · rwa [Equiv.apply_symm_apply]
      · rw [Equiv.apply_symm_apply]; exact hl
  have hsum : 0 ≤ ∑ p : Fin v × Fin v, (w t M K p + w t M K (turn D e p)
      + w t M K ((turn D e).symm p)) := sum_nonneg (fun p _ => per_pair p)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp, Equiv.sum_comp] at hsum
  have total : (∑ p : Fin v × Fin v, w t M K p) < 0 := by
    rw [Fintype.sum_prod_type]
    apply sum_neg
    · intro i _
      rw [rowSum t M K H (by unfold H; omega)]
      have hn : (∑ d ∈ range H, wt t M K (d+1)) < 0 := negative v hv adm
      omega
    · exact ⟨⟨0,by omega⟩,mem_univ _⟩
  omega

#print axioms upper
end Cyclic

/-! ## Develop -/

namespace Cyclic
open Finset
variable {v k : ℕ}
abbrev Weight := ℕ → ℤ
abbrev Inventory := Weight → ℤ

def hit (i j : ℕ) : ℤ := if j = i then 1 else 0

/-- Count only to one. Higher multiplicities do not require distinct witnesses. -/
structure Counts {α : Type} (n : ℤ) (P : α → Prop) : Prop where
  nn : 0 ≤ n
  get : 0 < n → ∃ x, P x
  pos : ∀ x, P x → 0 < n
  uniq : n = 1 → ∀ x y, P x → P y → x = y

theorem Counts.plus {α : Type} {P Q : α → Prop} {m n : ℤ}
    (a : Counts m P) (b : Counts n Q) : Counts (m+n) (fun x => P x ∨ Q x) where
  nn := add_nonneg a.nn b.nn
  get := by
    intro h
    by_cases p : 0 < m
    · obtain ⟨x,hx⟩ := a.get p
      exact ⟨x,Or.inl hx⟩
    obtain ⟨x,hx⟩ := b.get (by omega)
    exact ⟨x,Or.inr hx⟩
  pos := by
    rintro x (p|q)
    · exact add_pos_of_pos_of_nonneg (a.pos x p) b.nn
    · exact add_pos_of_nonneg_of_pos a.nn (b.pos x q)
  uniq := by
    have := a.nn
    have := b.nn
    rintro h x y (p|q) (r|s)
    · exact a.uniq (by have := a.pos x p; omega) _ _ p r
    · have := a.pos x p; have := b.pos y s; omega
    · have := b.pos x q; have := a.pos y r; omega
    · exact b.uniq (by have := b.pos x q; omega) _ _ q s

def Pack (v k : ℕ) (F : Inventory) : Prop :=
  ∃ S : Set (Set (Fin v)),
    (∀ b ∈ S, ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ b = {x,y,z} ∧
      k ≤ dist x z) ∧
    ∀ p q : Fin v, p ≠ q →
      Counts (F (hit (dist p q))) (fun b => b ∈ S ∧ p ∈ b ∧ q ∈ b)

theorem Pack.plus {F G : Inventory} (f : Pack v k F) (g : Pack v k G) :
    Pack v k (fun w => F w + G w) := by
  obtain ⟨S,hs,cs⟩ := f
  obtain ⟨T,ht,ct⟩ := g
  refine ⟨S ∪ T,?_,?_⟩
  · rintro b (h | h)
    · exact hs b h
    · exact ht b h
  intro p q hp
  have e : (fun b => b ∈ S ∪ T ∧ p ∈ b ∧ q ∈ b) =
      fun b => (b ∈ S ∧ p ∈ b ∧ q ∈ b) ∨ (b ∈ T ∧ p ∈ b ∧ q ∈ b) := by
    funext b
    simp only [Set.mem_union, or_and_right]
  rw [e]
  exact (cs p q hp).plus (ct p q hp)

theorem Pack.empty : Pack v k (fun _ => 0) := by
  refine ⟨∅,by simp,?_⟩
  intro p q _
  constructor <;> simp

theorem Pack.sum {a : ℕ} {F : ℕ → Inventory} (h : ∀ i < a, Pack v k (F i)) :
    Pack v k (fun w => ∑ i ∈ range a, F i w) := by
  induction a with
  | zero => simpa using (Pack.empty (v := v) (k := k))
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih fun i hi => h i (by omega)).plus (h n (by omega))

lemma close {p q s : Fin v} (a : steps s p < k) (b : steps s q < k) : dist p q < k := by
  unfold dist
  simp only [steps_cases] at *
  split_ifs at * <;> omega

theorem Pack.design {F : Inventory} (h : Pack v k F)
    (full : ∀ i, 0 < i → 2*i < v → F (hit i) = 1) (odd : v%2 = 1) :
    ∃ S : STS (Fin v), Good S (Equiv.refl _) k := by
  obtain ⟨S,hs,cs⟩ := h
  have triples : ∀ b ∈ S, ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ b = {x,y,z} := by
    intro b hb
    obtain ⟨x,y,z,hx,hy,hz,e,_⟩ := hs b hb
    exact ⟨x,y,z,hx,hy,hz,e⟩
  have pairs : ∀ p q : Fin v, p ≠ q → ∃! b, b ∈ S ∧ p ∈ b ∧ q ∈ b := by
    intro p q hp
    have c := cs p q hp
    rw [full _ (dist_pos _ _ hp) (by unfold dist; omega)] at c
    obtain ⟨b,hb⟩ := c.get (by decide)
    exact ⟨b,hb,fun t ht => c.uniq rfl t b ht hb⟩
  refine ⟨⟨S,triples,pairs⟩,?_⟩
  intro s b hb hw
  obtain ⟨x,y,z,_,_,_,rfl,hk⟩ := hs b hb
  exact (not_lt_of_ge hk) (close (s := s) (hw x (by simp)) (hw z (by simp)))

section
variable [NeZero v]
def Matches (p q a b t : Fin v) := (p=t+a ∧ q=t+b) ∨ (q=t+a ∧ p=t+b)

lemma shift (i j t : Fin v) : steps (t+i) (t+j) = steps i j := by
  simp [steps,add_sub_add_left_eq_sub]

lemma step_equiv (p q a b : Fin v) : steps p q = steps a b ↔
    ∃ t, p=t+a ∧ q=t+b := by
  constructor
  · intro h
    have e : q-p=b-a := Fin.ext h
    refine ⟨p-a,by simp,?_⟩
    calc
      q = (q-p)+p := by simp
      _ = _ := by rw [e]; abel
  · rintro ⟨t,rfl,rfl⟩
    exact shift a b t

omit [NeZero v] in
lemma diff (p q : Fin v) (h : p ≠ q) : steps p q + steps q p = v := by
  simp only [steps_cases]
  split_ifs <;> omega

lemma edge (odd : v%2=1) (p q a b : Fin v) (hp : p ≠ q)
    (F : Fin v → Set (Fin v)) :
    Counts (hit (dist p q) (dist a b)) (fun B => ∃ t, B = F t ∧ Matches p q a b t) := by
  have pq := diff p q hp
  have E (t) (ht : Matches p q a b t) :
      dist a b = dist p q := by
    rcases ht with ht|ht
    · have e := (step_equiv _ _ _ _).mpr ⟨t,ht⟩
      simp only [dist,e]
    · have e := (step_equiv _ _ _ _).mpr ⟨t,ht⟩
      rw [symm p q]
      simp only [dist,e]
  unfold hit
  constructor
  · split <;> omega
  · split
    · rename_i h
      intro _
      have e : steps p q = steps a b ∨ steps q p = steps a b := by
        unfold dist at h
        have := (b-a).isLt
        change steps a b < v at this
        omega
      rcases e with e|e
      · obtain ⟨t,ht⟩ := (step_equiv _ _ _ _).mp e
        exact ⟨F t,t,rfl,Or.inl ht⟩
      · obtain ⟨t,ht⟩ := (step_equiv _ _ _ _).mp e
        exact ⟨F t,t,rfl,Or.inr ht⟩
    · omega
  · rintro _ ⟨t,_,ht⟩
    rw [if_pos (E t ht)]
    decide
  · rintro _ _ _ ⟨t,rfl,h⟩ ⟨u,rfl,h'⟩
    have tn (z : Fin v) (hz : Matches p q a b z) : p+q=z+z+(a+b) := by
      rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> abel
    have hu := add_right_cancel ((tn t h).symm.trans (tn u h'))
    have eq : t=u := by
      have e := congrArg Fin.val hu
      simp only [Fin.val_add] at e
      have twice (x : Fin v) : (x.val+x.val)%v =
          if x.val+x.val < v then x.val+x.val else x.val+x.val-v := by
        split
        · exact Nat.mod_eq_of_lt (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [twice,twice] at e
      split_ifs at e <;> omega
    rw [eq]
end

lemma Pack.row {x y z : ℕ} (odd : v%2=1) (hx : 0<x) (hy : 0<y)
    (ax : 2*x<v) (ay : 2*y<v) (az : min (x+y) (v-(x+y)) = z) (hz : k ≤ z) :
    Pack v k (fun w => w x + w y + w z) := by
  let : NeZero v := ⟨by omega⟩
  let a : Fin v := 0
  let b : Fin v := ⟨x,by omega⟩
  let c : Fin v := ⟨x+y,by omega⟩
  have va : a.val = 0 := rfl
  have vb : b.val = x := rfl
  have vc : c.val = x+y := rfl
  have ab : dist a b = x := by unfold dist; rw [steps_cases, va,vb,if_pos (by omega)]; omega
  have bc : dist b c = y := by unfold dist; rw [steps_cases, vb,vc,if_pos (by omega)]; omega
  have ac : dist a c = z := by unfold dist; rw [steps_cases, va,vc,if_pos (by omega)]; omega
  let F (t : Fin v) : Set (Fin v) := {t+a,t+b,t+c}
  refine ⟨Set.range F,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    refine ⟨t+a,t+b,t+c,?_,?_,?_,rfl,?_⟩
    · exact fun h => (show a ≠ b by omega) (add_left_cancel h)
    · exact fun h => (show b ≠ c by omega) (add_left_cancel h)
    · exact fun h => (show c ≠ a by omega) (add_left_cancel h)
    · unfold dist; rw [shift]; change k ≤ dist a c; rwa [ac]
  intro p q hp
  have proof := ((edge odd p q a b hp F).plus (edge odd p q b c hp F)).plus
      (edge odd p q a c hp F)
  rw [ab,bc,ac] at proof
  have e : (fun B => B ∈ Set.range F ∧ p ∈ B ∧ q ∈ B) =
      (fun B => ((∃ t, B=F t ∧ Matches p q a b t) ∨
        (∃ t, B=F t ∧ Matches p q b c t)) ∨ (∃ t, B=F t ∧ Matches p q a c t)) := by
    funext B
    apply propext
    constructor
    · rintro ⟨⟨t,rfl⟩,hp',hq'⟩
      suffices (Matches p q a b t ∨ Matches p q b c t) ∨ Matches p q a c t by
        rcases this with (h|h)|h
        · exact Or.inl (Or.inl ⟨t,rfl,h⟩)
        · exact Or.inl (Or.inr ⟨t,rfl,h⟩)
        · exact Or.inr ⟨t,rfl,h⟩
      simp only [F, Set.mem_insert_iff,Set.mem_singleton_iff] at hp' hq'
      unfold Matches
      grind
    · rintro ((⟨t,rfl,h⟩|⟨t,rfl,h⟩)|⟨t,rfl,h⟩) <;>
        refine ⟨⟨t,rfl⟩,?_⟩ <;> simp only [F,Set.mem_insert_iff,Set.mem_singleton_iff] <;>
        unfold Matches at h <;> grind
  rw [e]
  exact proof
end Cyclic

/-! ## Runs -/

namespace Cyclic
open Finset
variable {v k : ℕ}

def R (w : Weight) (i : ℕ) := ∑ j ∈ range i, w (j+1)
def P (w : Weight) : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | n+2 => P w n + w (n+1)

lemma R_add (w : Weight) (i : ℕ) : R w (i+1) = R w i + w (i+1) :=
  sum_range_succ _ _
lemma P_add (w : Weight) (i : ℕ) : P w (i+2) = P w i + w (i+1) := by rw [P]
@[simp] lemma P_zero (w : Weight) : P w 0 = 0 := by rw [P]
@[simp] lemma P_one (w : Weight) : P w 1 = 0 := by rw [P]
@[simp] lemma R_zero (w : Weight) : R w 0 = 0 := by simp [R]

lemma RP (w : Weight) (i : ℕ) : R w i = P w i + P w (i+1) := by
  induction i with
  | zero => simp
  | succ i ih => rw [R_add,ih,P_add]; abel

lemma P_run (w : Weight) (d L : ℕ) :
    ∑ i ∈ range L, w (d+2*i+1) = P w (d+2*L) - P w d := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, show d+2*(L+1)=d+2*L+2 by omega,P_add]
    abel

lemma R_run (w : Weight) (d L : ℕ) :
    ∑ i ∈ range L, w (d+i+1) = R w (d+L) - R w d := by
  unfold R
  rw [sum_range_add]
  abel

lemma R_rev (w : Weight) (d L : ℕ) :
    ∑ i ∈ range L, w (d+L-i) = R w (d+L) - R w d := by
  rw [← R_run, ← sum_range_reflect (fun i => w (d+i+1)) L]
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  rw [show d+L-i = d+(L-1-i)+1 by omega]

def flat (v N : ℕ) (w : Weight) (i : ℕ) := w (min (N+i) (v-(N+i)))

/-- Positions X+L-i, X+L+D+i+1, differences D+2*i+1. -/
def run (v N X D L : ℕ) : Inventory :=
  fun w => P w (D+2*L) - P w D +
    (R (flat v N w) (X+L) - R (flat v N w) X) +
    (R (flat v N w) (X+L+D+L) - R (flat v N w) (X+L+D))

theorem Pack.runRows {N s X D L : ℕ} (eq : v = 2*(N+2*s)+1)
    (lo : k ≤ N+1) (rn : X+L+D+L ≤ 2*s+1) (ds : D+2*L ≤ s+1) :
    Pack v k (run v N X D L) := by
  let F : ℕ → Inventory := fun i w =>
    w (D+2*i+1) + flat v N w (X+L-i) + flat v N w (X+L+D+i+1)
  have rows : ∀ i < L, Pack v k (F i) := by
    intro i hi
    have e : min (N+(X+L-i)) (v-(N+(X+L-i))) = N+(X+L-i) := by omega
    unfold F flat
    simp only [e]
    apply Pack.row <;> omega
  have e : run v N X D L = fun w => ∑ i ∈ range L, F i w := by
    funext w
    unfold run F
    rw [sum_add_distrib,sum_add_distrib,P_run,R_rev,R_run]
  rw [e]
  exact Pack.sum rows

theorem hook {N s : ℕ} (eq : v = 2*(N+2*s)+1) (hs : 1 ≤ s) (w : Weight) :
    R (flat v N w) (2*s+1) - R (flat v N w) (2*s) =
    R (flat v N w) (2*s) - R (flat v N w) (2*s-1) := by
  have e : flat v N w (2*s+1) = flat v N w (2*s) := by
    unfold flat
    congr 1
    omega
  have e' := R_add (flat v N w) (2*s-1)
  rw [show 2*s-1+1 = 2*s by omega] at e'
  rw [R_add,e]
  omega

theorem flat_sum {N s : ℕ} (eq : v = 2*(N+2*s)+1) (w : Weight) :
    R (flat v N w) (2*s) = R w (N+2*s) - R w N := by
  rw [← R_run]
  unfold R
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  unfold flat
  congr 1
  omega
end Cyclic

/-! ## Endpoint -/
namespace Cyclic
variable {v k N : ℕ}

theorem Pack.change {F G : Inventory} (p : Pack v k F) (e : ∀ w, F w = G w) : Pack v k G :=
  (funext e : F = G) ▸ p

def ending (v N s : ℕ) : Inventory :=
  fun w => R w s + R (flat v N w) (2*s)

theorem small1  (eq : v = 2*(N+2*1)+1) (lo : k ≤ N+1) :
    Pack v k (ending v N 1) := by
  have p0 := Pack.runRows (X := 0) (D := 0) (L := 1) eq lo (by omega) (by omega)
  have res := p0
  refine Pack.change res ?_
  intro w
  unfold ending run
  rw [RP w 1]
  ring_nf
  simp only [P_zero,P_one,R_zero]
  ring

theorem small2  (eq : v = 2*(N+2*2)+1) (lo : k ≤ N+1) :
    Pack v k (ending v N 2) := by
  have p0 := Pack.runRows (X := 0) (D := 0) (L := 1) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := 2) (D := 1) (L := 1) eq lo (by omega) (by omega)
  have res := (p0.plus p1)
  refine Pack.change res ?_
  intro w
  unfold ending run
  rw [RP w 2]
  have h := hook eq (by omega) w
  rw [show 2*2-1 = 3 by omega] at h
  ring_nf at h ⊢
  simp only [P_zero,P_one,R_zero] at *
  linarith only [h]

theorem small3  (eq : v = 2*(N+2*3)+1) (lo : k ≤ N+1) :
    Pack v k (ending v N 3) := by
  have p0 := Pack.runRows (X := 1) (D := 0) (L := 1) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := 0) (D := 2) (L := 1) eq lo (by omega) (by omega)
  have p2 := Pack.runRows (X := 4) (D := 1) (L := 1) eq lo (by omega) (by omega)
  have res := ((p0.plus p1).plus p2)
  refine Pack.change res ?_
  intro w
  unfold ending run
  rw [RP w 3]
  have h := hook eq (by omega) w
  rw [show 2*3-1 = 5 by omega] at h
  ring_nf at h ⊢
  simp only [P_zero,P_one,R_zero] at *
  linarith only [h]

theorem class0 (u : ℕ) (eq : v = 2*(N+2*(4*u+4))+1) (lo : k ≤ N+1) :
    Pack v k (ending v N (4*u+4)) := by
  have p0 := Pack.runRows (X := (1*u+1)) (D := 1) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := (5*u+5)) (D := 0) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p2 := Pack.runRows (X := 1) (D := (2*u+2)) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p3 := Pack.runRows (X := (4*u+3)) (D := (2*u+1)) (L := (1*u+2)) eq lo (by omega) (by omega)
  have p4 := Pack.runRows (X := 0) (D := (2*u+0)) (L := 1) eq lo (by omega) (by omega)
  have p5 := Pack.runRows (X := (3*u+2)) (D := (4*u+2)) (L := 1) eq lo (by omega) (by omega)
  have res := (((((p0.plus p1).plus p2).plus p3).plus p4).plus p5)
  refine Pack.change res ?_
  intro w
  unfold ending run
  rw [RP w (4*u+4)]
  ring_nf
  simp only [P_zero,P_one,R_zero]
  ring

theorem class1 (u : ℕ) (eq : v = 2*(N+2*(4*u+5))+1) (lo : k ≤ N+1) :
    Pack v k (ending v N (4*u+5)) := by
  have p0 := Pack.runRows (X := (1*u+2)) (D := 1) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := (5*u+7)) (D := 0) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p2 := Pack.runRows (X := 0) (D := (2*u+2)) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p3 := Pack.runRows (X := (4*u+5)) (D := (2*u+3)) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p4 := Pack.runRows (X := (1*u+1)) (D := (4*u+4)) (L := 1) eq lo (by omega) (by omega)
  have p5 := Pack.runRows (X := (2*u+2)) (D := (2*u+1)) (L := 1) eq lo (by omega) (by omega)
  have res := (((((p0.plus p1).plus p2).plus p3).plus p4).plus p5)
  refine Pack.change res ?_
  intro w
  unfold ending run
  rw [RP w (4*u+5)]
  ring_nf
  simp only [P_zero,P_one,R_zero]
  ring

theorem class2 (u : ℕ) (eq : v = 2*(N+2*(4*u+6))+1) (lo : k ≤ N+1) :
    Pack v k (ending v N (4*u+6)) := by
  have p0 := Pack.runRows (X := (1*u+3)) (D := 0) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := (5*u+8)) (D := 1) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p2 := Pack.runRows (X := 0) (D := (2*u+3)) (L := (1*u+2)) eq lo (by omega) (by omega)
  have p3 := Pack.runRows (X := (4*u+7)) (D := (2*u+4)) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p4 := Pack.runRows (X := (1*u+2)) (D := (4*u+4)) (L := 1) eq lo (by omega) (by omega)
  have p5 := Pack.runRows (X := (6*u+9)) (D := (2*u+2)) (L := 1) eq lo (by omega) (by omega)
  have res := (((((p0.plus p1).plus p2).plus p3).plus p4).plus p5)
  refine Pack.change res ?_
  intro w
  unfold ending run
  rw [RP w (4*u+6)]
  have h := hook eq (by omega) w
  rw [show 2*(4*u+6)-1 = (8*u+11) by omega] at h
  ring_nf at h ⊢
  simp only [P_zero,P_one,R_zero] at *
  linarith only [h]

theorem class3 (u : ℕ) (eq : v = 2*(N+2*(4*u+7))+1) (lo : k ≤ N+1) :
    Pack v k (ending v N (4*u+7)) := by
  have p0 := Pack.runRows (X := (1*u+2)) (D := 0) (L := (1*u+2)) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := (5*u+9)) (D := 1) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p2 := Pack.runRows (X := 0) (D := (2*u+5)) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p3 := Pack.runRows (X := (4*u+7)) (D := (2*u+4)) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p4 := Pack.runRows (X := (1*u+1)) (D := (4*u+6)) (L := 1) eq lo (by omega) (by omega)
  have p5 := Pack.runRows (X := (6*u+10)) (D := (2*u+3)) (L := 1) eq lo (by omega) (by omega)
  have res := (((((p0.plus p1).plus p2).plus p3).plus p4).plus p5)
  refine Pack.change res ?_
  intro w
  unfold ending run
  rw [RP w (4*u+7)]
  have h := hook eq (by omega) w
  rw [show 2*(4*u+7)-1 = (8*u+13) by omega] at h
  ring_nf at h ⊢
  simp only [P_zero,P_one,R_zero] at *
  linarith only [h]

theorem endpoints (s : ℕ) (pos : 1 ≤ s) (eq : v = 2*(N+2*s)+1) (lo : k ≤ N+1) :
    Pack v k (ending v N s) := by
  have h : s=1 ∨ s=2 ∨ s=3 ∨ s=4*(s/4-1)+4 ∨ s=4*(s/4-1)+5 ∨
      s=4*(s/4-1)+6 ∨ s=4*(s/4-1)+7 := by omega
  rcases h with h|h|h|h|h|h|h <;> rw [h] at eq ⊢
  · exact small1 eq lo
  · exact small2 eq lo
  · exact small3 eq lo
  · exact class0 _ eq lo
  · exact class1 _ eq lo
  · exact class2 _ eq lo
  · exact class3 _ eq lo

#print axioms endpoints
end Cyclic

/-! ## Bands -/

namespace Cyclic
open Finset
variable {v k X Y L : ℕ}

/-- x and y each increase by one. -/
def rise (X Y L : ℕ) : Inventory :=
  fun w => (R w (X+L) - R w X) + (R w (Y+L) - R w Y) +
    (P w (X+Y+1+2*L) - P w (X+Y+1))

theorem rising (odd : v%2=1) (high : 2*(X+Y+2*L)<v) (low : k ≤ X+Y+2) :
    Pack v k (rise X Y L) := by
  let F : ℕ → Inventory := fun i w => w (X+i+1)+w (Y+i+1)+w (X+Y+1+2*i+1)
  have rows : ∀ i < L, Pack v k (F i) := by
    intro i hi
    unfold F
    apply Pack.row <;> omega
  apply (Pack.sum rows).change
  intro w
  unfold F rise
  rw [sum_add_distrib,sum_add_distrib,R_run,R_run,P_run]

/-- x decreases by one while y increases by two. -/
def slope (X Y L : ℕ) : Inventory :=
  fun w => (R w (X+L) - R w X) + (P w (Y+2*L) - P w Y) +
      (R w (X+L+Y+L) - R w (X+L+Y))

theorem sloping (odd : v%2=1) (high : 2*(X+Y+2*L)<v) (low : k ≤ X+L+Y+1) :
    Pack v k (slope X Y L) := by
  let F : ℕ → Inventory := fun i w => w (X+L-i)+w (Y+2*i+1)+w (X+L+Y+i+1)
  have rows : ∀ i < L, Pack v k (F i) := by
    intro i hi
    unfold F
    apply Pack.row <;> omega
  apply (Pack.sum rows).change
  intro w
  unfold F slope
  rw [sum_add_distrib,sum_add_distrib,R_rev,P_run,R_run]

def single (x : ℕ) : Inventory := fun w => P w (x+2) - P w x
lemma single_eq (x : ℕ) (w : Weight) : single x w = w (x+1) := by
  unfold single
  rw [P_add]
  abel

theorem insertRow {x y z : ℕ} (odd : v%2=1) (hx : 2*(x+1)<v) (hy : 2*(y+1)<v)
    (eq : min (x+y+2) (v-(x+y+2)) = z+1) (hz : k ≤ z+1) :
    Pack v k (fun w => single x w + single y w + single z w) := by
  simp only [single_eq]
  apply Pack.row <;> omega

def middle (s N : ℕ) : Inventory := fun w => R w N - R w s

theorem complete {s N : ℕ} (pos : 1 ≤ s) (eq : v = 2*(N+2*s)+1)
    (lo : k ≤ N+1) (mid : Pack v k (middle s N)) :
    ∃ S : STS (Fin v), Good S (Equiv.refl _) k := by
  have p := mid.plus (endpoints _ pos eq lo)
  apply p.design _ (by omega)
  intro i hi hi'
  unfold middle ending
  rw [flat_sum eq]
  have e : R (hit i) (N+2*s)=1 := by
    unfold R hit
    rw [sum_eq_single_of_mem (i-1) (by rw [mem_range]; omega)]
    · rw [if_pos (by omega)]
    · intro j _ hn
      rw [if_neg (by omega)]
  omega

theorem attained (t : ℕ) (ht : 2 ≤ t) :
    ∃ S : STS (Fin (18*t+7)), Good S (Equiv.refl _) (5*t+3) := by
  apply complete (s := t) (N := 7*t+3) (by omega) (by omega) (by omega)
  have odd : (18*t+7)%2=1 := by omega
  have a := rising (k := 5*t+3) (X := t) (Y := 4*t+1) (L := t+1)
    odd (by omega) (by omega)
  have b := rising (k := 5*t+3) (X := 2*t+1) (Y := 3*t+1) (L := t)
    odd (by omega) (by omega)
  refine (a.plus b).change ?_
  intro w
  unfold rise middle
  simp only [RP]
  ring_nf

#print axioms attained
end Cyclic

/-! ## Cosets -/

namespace Cyclic
variable {v k : ℕ}

def coset (v a i : ℕ) : Set (Fin v) :=
  {x | x.val = i ∨ x.val = i+a ∨ x.val = i+2*a}

lemma coset_spec {a i : ℕ} (eq : v=3*a) (hi : i<a) (p q : Fin v)
    (hp : p ∈ coset v a i) (ne : p ≠ q) :
    q ∈ coset v a i ↔ dist p q = a := by
  simp only [coset,Set.mem_ofPred_eq,dist,steps_cases] at hp ⊢
  split <;> omega

theorem shortOrbit {u : ℕ} (eq : v=3*(u+1)) (hk : k ≤ u+1) : Pack v k (single u) := by
  let a := u+1
  have ha : v=3*a := eq
  refine ⟨{b | ∃ i < a, b = coset v a i},?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    let p : Fin v := ⟨i,by omega⟩
    let q : Fin v := ⟨i+a,by omega⟩
    let r : Fin v := ⟨i+2*a,by omega⟩
    have hp : p.val=i := rfl
    have hq : q.val=i+a := rfl
    have hr : r.val=i+2*a := rfl
    refine ⟨p,q,r,by omega,by omega,by omega,?_,?_⟩
    · ext x
      simp only [coset, Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
      omega
    have e : dist p r = a :=
      (coset_spec ha hi p r (Or.inl hp) (by omega)).mp (Or.inr (Or.inr hr))
    rw [e]
    exact hk
  intro p q ne
  rw [single_eq]
  change Counts (hit (dist p q) a) _
  unfold hit
  constructor
  · split <;> omega
  · split
    · rename_i h
      intro _
      have avail : ∃ i < a, p ∈ coset v a i := by
        by_cases h₁ : p.val < a
        · exact ⟨_,h₁,Or.inl rfl⟩
        by_cases h₂ : p.val < 2*a
        · exact ⟨p.val-a,by omega,Or.inr (Or.inl (by omega))⟩
        exact ⟨p.val-2*a,by omega,Or.inr (Or.inr (by omega))⟩
      obtain ⟨i,hi,hp⟩ := avail
      exact ⟨_,⟨i,hi,rfl⟩,hp,(coset_spec ha hi p q hp ne).mpr h.symm⟩
    · omega
  · rintro _ ⟨⟨i,hi,rfl⟩,hp,hq⟩
    rw [if_pos ((coset_spec ha hi p q hp ne).mp hq).symm]
    decide
  · rintro _ _ _ ⟨⟨i,hi,rfl⟩,hp,_⟩ ⟨⟨j,hj,rfl⟩,hp',_⟩
    simp only [coset,Set.mem_ofPred_eq] at hp hp'
    rw [show i=j by omega]

end Cyclic

/-! ## Middle -/

namespace Cyclic
set_option maxHeartbeats 2000000

theorem case1 (u : ℕ) :
    ∃ S : STS (Fin (18*u+37)), Good S (Equiv.refl _) (5*u+10) := by
  apply complete (s := (1*u+1)) (N := (7*u+16)) (by omega) (by omega) (by omega)
  have odd : (18*u+37)%2=1 := by omega
  have p0 := sloping (k := (5*u+10)) (X := (4*u+7)) (Y := (1*u+4)) (L := (1*u+1)) odd (by omega) (by omega)
  have p1 := sloping (k := (5*u+10)) (X := (3*u+5)) (Y := (1*u+3)) (L := (1*u+1)) odd (by omega) (by omega)
  have p2 := insertRow (k := (5*u+10)) (x := (1*u+1)) (y := (5*u+8)) (z := (6*u+10)) odd (by omega) (by omega) (by omega) (by omega)
  have p3 := insertRow (k := (5*u+10)) (x := (1*u+2)) (y := (6*u+11)) (z := (7*u+14)) odd (by omega) (by omega) (by omega) (by omega)
  have p4 := insertRow (k := (5*u+10)) (x := (4*u+6)) (y := (7*u+13)) (z := (7*u+15)) odd (by omega) (by omega) (by omega) (by omega)
  refine ((((p0.plus p1).plus p2).plus p3).plus p4).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf

theorem case3 (u : ℕ) :
    ∃ S : STS (Fin (18*u+39)), Good S (Equiv.refl _) (5*u+11) := by
  apply complete (s := (1*u+2)) (N := (7*u+15)) (by omega) (by omega) (by omega)
  have odd : (18*u+39)%2=1 := by omega
  have p0 := sloping (k := (5*u+11)) (X := (1*u+2)) (Y := (3*u+6)) (L := (1*u+2)) odd (by omega) (by omega)
  have p1 := sloping (k := (5*u+11)) (X := (2*u+4)) (Y := (3*u+7)) (L := (1*u+2)) odd (by omega) (by omega)
  have p2 := shortOrbit (v := (18*u+39)) (k := (5*u+11)) (u := (6*u+12)) (by omega) (by omega)
  refine ((p0.plus p1).plus p2).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf

theorem case9e (u : ℕ) :
    ∃ S : STS (Fin (36*u+117)), Good S (Equiv.refl _) (10*u+31) := by
  apply complete (s := (2*u+6)) (N := (14*u+46)) (by omega) (by omega) (by omega)
  have odd : (36*u+117)%2=1 := by omega
  have p0 := sloping (k := (10*u+31)) (X := (2*u+6)) (Y := (8*u+28)) (L := (1*u+1)) odd (by omega) (by omega)
  have p1 := sloping (k := (10*u+31)) (X := (3*u+8)) (Y := (8*u+24)) (L := 1) odd (by omega) (by omega)
  have p2 := sloping (k := (10*u+31)) (X := (3*u+10)) (Y := (6*u+18)) (L := (1*u+2)) odd (by omega) (by omega)
  have p3 := sloping (k := (10*u+31)) (X := (4*u+13)) (Y := (8*u+25)) (L := (1*u+2)) odd (by omega) (by omega)
  have p4 := sloping (k := (10*u+31)) (X := (5*u+16)) (Y := (6*u+23)) (L := (1*u+0)) odd (by omega) (by omega)
  have p5 := sloping (k := (10*u+31)) (X := (6*u+17)) (Y := (6*u+19)) (L := 1) odd (by omega) (by omega)
  have p6 := insertRow (k := (10*u+31)) (x := (3*u+7)) (y := (11*u+34)) (z := (14*u+42)) odd (by omega) (by omega) (by omega) (by omega)
  have p7 := insertRow (k := (10*u+31)) (x := (3*u+9)) (y := (10*u+29)) (z := (13*u+39)) odd (by omega) (by omega) (by omega) (by omega)
  have p8 := insertRow (k := (10*u+31)) (x := (4*u+12)) (y := (8*u+23)) (z := (12*u+36)) odd (by omega) (by omega) (by omega) (by omega)
  have p9 := insertRow (k := (10*u+31)) (x := (5*u+15)) (y := (6*u+16)) (z := (11*u+32)) odd (by omega) (by omega) (by omega) (by omega)
  have p10 := insertRow (k := (10*u+31)) (x := (6*u+21)) (y := (8*u+22)) (z := (14*u+44)) odd (by omega) (by omega) (by omega) (by omega)
  have p11 := insertRow (k := (10*u+31)) (x := (8*u+26)) (y := (14*u+43)) (z := (14*u+45)) odd (by omega) (by omega) (by omega) (by omega)
  have p12 := shortOrbit (v := (36*u+117)) (k := (10*u+31)) (u := (12*u+38)) (by omega) (by omega)
  refine ((((((((((((p0.plus p1).plus p2).plus p3).plus p4).plus p5).plus p6).plus p7).plus p8).plus p9).plus p10).plus p11).plus p12).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf

theorem case9o (u : ℕ) :
    ∃ S : STS (Fin (36*u+63)), Good S (Equiv.refl _) (10*u+17) := by
  apply complete (s := (2*u+3)) (N := (14*u+25)) (by omega) (by omega) (by omega)
  have odd : (36*u+63)%2=1 := by omega
  have p0 := sloping (k := (10*u+17)) (X := (2*u+4)) (Y := (8*u+14)) (L := (1*u+1)) odd (by omega) (by omega)
  have p1 := sloping (k := (10*u+17)) (X := (3*u+6)) (Y := (6*u+10)) (L := (1*u+1)) odd (by omega) (by omega)
  have p2 := sloping (k := (10*u+17)) (X := (4*u+7)) (Y := (6*u+11)) (L := (2*u+3)) odd (by omega) (by omega)
  have p3 := insertRow (k := (10*u+17)) (x := (2*u+3)) (y := (8*u+12)) (z := (10*u+16)) odd (by omega) (by omega) (by omega) (by omega)
  have p4 := insertRow (k := (10*u+17)) (x := (3*u+5)) (y := (11*u+18)) (z := (14*u+24)) odd (by omega) (by omega) (by omega) (by omega)
  have p5 := shortOrbit (v := (36*u+63)) (k := (10*u+17)) (u := (12*u+20)) (by omega) (by omega)
  refine (((((p0.plus p1).plus p2).plus p3).plus p4).plus p5).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf

theorem case13e (u : ℕ) :
    ∃ S : STS (Fin (36*u+49)), Good S (Equiv.refl _) (10*u+13) := by
  apply complete (s := (2*u+2)) (N := (14*u+20)) (by omega) (by omega) (by omega)
  have odd : (36*u+49)%2=1 := by omega
  have p0 := sloping (k := (10*u+13)) (X := (2*u+2)) (Y := (8*u+11)) (L := (1*u+1)) odd (by omega) (by omega)
  have p1 := sloping (k := (10*u+13)) (X := (3*u+4)) (Y := (6*u+7)) (L := (1*u+1)) odd (by omega) (by omega)
  have p2 := sloping (k := (10*u+13)) (X := (4*u+5)) (Y := (6*u+8)) (L := (2*u+2)) odd (by omega) (by omega)
  have p3 := insertRow (k := (10*u+13)) (x := (3*u+3)) (y := (11*u+13)) (z := (14*u+17)) odd (by omega) (by omega) (by omega) (by omega)
  have p4 := insertRow (k := (10*u+13)) (x := (8*u+9)) (y := (14*u+18)) (z := (14*u+19)) odd (by omega) (by omega) (by omega) (by omega)
  refine ((((p0.plus p1).plus p2).plus p3).plus p4).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf

theorem case13o (u : ℕ) :
    ∃ S : STS (Fin (36*u+67)), Good S (Equiv.refl _) (10*u+19) := by
  apply complete (s := (2*u+3)) (N := (14*u+27)) (by omega) (by omega) (by omega)
  have odd : (36*u+67)%2=1 := by omega
  have p0 := sloping (k := (10*u+19)) (X := (2*u+3)) (Y := (8*u+17)) (L := (1*u+1)) odd (by omega) (by omega)
  have p1 := sloping (k := (10*u+19)) (X := (3*u+5)) (Y := (6*u+11)) (L := (1*u+2)) odd (by omega) (by omega)
  have p2 := sloping (k := (10*u+19)) (X := (4*u+7)) (Y := (6*u+12)) (L := (2*u+3)) odd (by omega) (by omega)
  have p3 := insertRow (k := (10*u+19)) (x := (3*u+4)) (y := (11*u+20)) (z := (14*u+25)) odd (by omega) (by omega) (by omega) (by omega)
  have p4 := insertRow (k := (10*u+19)) (x := (6*u+10)) (y := (8*u+15)) (z := (14*u+26)) odd (by omega) (by omega) (by omega) (by omega)
  refine ((((p0.plus p1).plus p2).plus p3).plus p4).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf

theorem case15e (u : ℕ) :
    ∃ S : STS (Fin (36*u+51)), Good S (Equiv.refl _) (10*u+13) := by
  apply complete (s := (2*u+2)) (N := (14*u+21)) (by omega) (by omega) (by omega)
  have odd : (36*u+51)%2=1 := by omega
  have p0 := rising (k := (10*u+13)) (X := (2*u+3)) (Y := (8*u+10)) (L := (1*u+0)) odd (by omega) (by omega)
  have p1 := rising (k := (10*u+13)) (X := (3*u+5)) (Y := (9*u+12)) (L := (1*u+0)) odd (by omega) (by omega)
  have p2 := rising (k := (10*u+13)) (X := (4*u+5)) (Y := (6*u+7)) (L := (1*u+1)) odd (by omega) (by omega)
  have p3 := rising (k := (10*u+13)) (X := (5*u+7)) (Y := (7*u+9)) (L := (1*u+0)) odd (by omega) (by omega)
  have p4 := insertRow (k := (10*u+13)) (x := (2*u+2)) (y := (12*u+14)) (z := (14*u+17)) odd (by omega) (by omega) (by omega) (by omega)
  have p5 := insertRow (k := (10*u+13)) (x := (3*u+3)) (y := (7*u+8)) (z := (10*u+12)) odd (by omega) (by omega) (by omega) (by omega)
  have p6 := insertRow (k := (10*u+13)) (x := (3*u+4)) (y := (9*u+10)) (z := (12*u+15)) odd (by omega) (by omega) (by omega) (by omega)
  have p7 := insertRow (k := (10*u+13)) (x := (5*u+6)) (y := (9*u+11)) (z := (14*u+18)) odd (by omega) (by omega) (by omega) (by omega)
  have p8 := insertRow (k := (10*u+13)) (x := (8*u+9)) (y := (14*u+19)) (z := (14*u+20)) odd (by omega) (by omega) (by omega) (by omega)
  have p9 := shortOrbit (v := (36*u+51)) (k := (10*u+13)) (u := (12*u+16)) (by omega) (by omega)
  refine (((((((((p0.plus p1).plus p2).plus p3).plus p4).plus p5).plus p6).plus p7).plus p8).plus p9).change ?_
  intro w
  simp only [middle,rise,single,RP]
  ring_nf

theorem case15o (u : ℕ) :
    ∃ S : STS (Fin (36*u+69)), Good S (Equiv.refl _) (10*u+18) := by
  apply complete (s := (2*u+3)) (N := (14*u+28)) (by omega) (by omega) (by omega)
  have odd : (36*u+69)%2=1 := by omega
  have p0 := rising (k := (10*u+18)) (X := (2*u+4)) (Y := (8*u+14)) (L := (1*u+1)) odd (by omega) (by omega)
  have p1 := rising (k := (10*u+18)) (X := (3*u+6)) (Y := (9*u+16)) (L := (1*u+1)) odd (by omega) (by omega)
  have p2 := rising (k := (10*u+18)) (X := (4*u+7)) (Y := (6*u+10)) (L := (1*u+1)) odd (by omega) (by omega)
  have p3 := rising (k := (10*u+18)) (X := (5*u+10)) (Y := (7*u+13)) (L := (1*u+0)) odd (by omega) (by omega)
  have p4 := insertRow (k := (10*u+18)) (x := (2*u+3)) (y := (12*u+20)) (z := (14*u+24)) odd (by omega) (by omega) (by omega) (by omega)
  have p5 := insertRow (k := (10*u+18)) (x := (3*u+5)) (y := (7*u+11)) (z := (10*u+17)) odd (by omega) (by omega) (by omega) (by omega)
  have p6 := insertRow (k := (10*u+18)) (x := (5*u+8)) (y := (7*u+12)) (z := (12*u+21)) odd (by omega) (by omega) (by omega) (by omega)
  have p7 := insertRow (k := (10*u+18)) (x := (5*u+9)) (y := (9*u+15)) (z := (14*u+25)) odd (by omega) (by omega) (by omega) (by omega)
  have p8 := insertRow (k := (10*u+18)) (x := (8*u+13)) (y := (14*u+26)) (z := (14*u+27)) odd (by omega) (by omega) (by omega) (by omega)
  have p9 := shortOrbit (v := (36*u+69)) (k := (10*u+18)) (u := (12*u+22)) (by omega) (by omega)
  refine (((((((((p0.plus p1).plus p2).plus p3).plus p4).plus p5).plus p6).plus p7).plus p8).plus p9).change ?_
  intro w
  simp only [middle,rise,single,RP]
  ring_nf

theorem exception2 :
    ∃ S : STS (Fin 45), Good S (Equiv.refl _) 11 := by
  apply complete (s := 2) (N := 18) (by omega) (by omega) (by omega)
  have odd : 45%2=1 := by omega
  have p0 := insertRow (k := 11) (x := 4) (y := 8) (z := 13) odd (by omega) (by omega) (by omega) (by omega)
  have p1 := insertRow (k := 11) (x := 2) (y := 7) (z := 10) odd (by omega) (by omega) (by omega) (by omega)
  have p2 := insertRow (k := 11) (x := 5) (y := 6) (z := 12) odd (by omega) (by omega) (by omega) (by omega)
  have p3 := insertRow (k := 11) (x := 9) (y := 16) (z := 17) odd (by omega) (by omega) (by omega) (by omega)
  have p4 := insertRow (k := 11) (x := 3) (y := 11) (z := 15) odd (by omega) (by omega) (by omega) (by omega)
  have p5 := shortOrbit (v := 45) (k := 11) (u := 14) (by omega) (by omega)
  refine (((((p0.plus p1).plus p2).plus p3).plus p4).plus p5).change ?_
  intro w
  simp only [middle,single,RP]
  ring_nf

theorem exception4 :
    ∃ S : STS (Fin 81), Good S (Equiv.refl _) 21 := by
  apply complete (s := 4) (N := 32) (by omega) (by omega) (by omega)
  have odd : 81%2=1 := by omega
  have p0 := insertRow (k := 21) (x := 4) (y := 18) (z := 23) odd (by omega) (by omega) (by omega) (by omega)
  have p1 := insertRow (k := 21) (x := 5) (y := 14) (z := 20) odd (by omega) (by omega) (by omega) (by omega)
  have p2 := insertRow (k := 21) (x := 6) (y := 22) (z := 29) odd (by omega) (by omega) (by omega) (by omega)
  have p3 := insertRow (k := 21) (x := 10) (y := 13) (z := 24) odd (by omega) (by omega) (by omega) (by omega)
  have p4 := insertRow (k := 21) (x := 7) (y := 19) (z := 27) odd (by omega) (by omega) (by omega) (by omega)
  have p5 := insertRow (k := 21) (x := 9) (y := 11) (z := 21) odd (by omega) (by omega) (by omega) (by omega)
  have p6 := insertRow (k := 21) (x := 8) (y := 16) (z := 25) odd (by omega) (by omega) (by omega) (by omega)
  have p7 := insertRow (k := 21) (x := 12) (y := 15) (z := 28) odd (by omega) (by omega) (by omega) (by omega)
  have p8 := insertRow (k := 21) (x := 17) (y := 30) (z := 31) odd (by omega) (by omega) (by omega) (by omega)
  have p9 := shortOrbit (v := 81) (k := 21) (u := 26) (by omega) (by omega)
  refine (((((((((p0.plus p1).plus p2).plus p3).plus p4).plus p5).plus p6).plus p7).plus p8).plus p9).change ?_
  intro w
  simp only [middle,single,RP]
  ring_nf
end Cyclic

/-! ## Limit -/

namespace Cyclic

/-- All STS on these positions, with all orderings allowed. -/
def feasible (v : ℕ) : Set ℕ :=
  {k | ∃ (S : STS (Fin v)) (e : Fin v ≃ Fin v), Good S e k}

noncomputable def Lc (v : ℕ) := sSup (feasible v)

def admissible (v : ℕ) : Prop := v%6=1 ∨ v%6=3

lemma witnesses {v : ℕ} (hv : 37 ≤ v) (adm : admissible v) :
    ∃ k ∈ feasible v, (5*v+19)/18 ≤ k+2 := by
  unfold admissible at adm
  suffices ∃ k, (∃ S : STS (Fin v), Good S (Equiv.refl _) k) ∧
      (5*v+19)/18 ≤ k+2 by
    obtain ⟨k,⟨S,hs⟩,h⟩ := this
    exact ⟨k,⟨S,_,hs⟩,h⟩
  have cases : (∃ u, v=18*u+37) ∨ (∃ u, v=18*u+39) ∨
      (∃ t, 2 ≤ t ∧ v=18*t+7) ∨ (∃ u, v=36*u+117) ∨
      (∃ u, v=36*u+63) ∨ (∃ u, v=36*u+49) ∨ (∃ u, v=36*u+67) ∨
      (∃ u, v=36*u+51) ∨ (∃ u, v=36*u+69) ∨ v=45 ∨ v=81 := by
    by_cases a : v%18=1
    · exact Or.inl ⟨v/18-2,by omega⟩
    right
    by_cases b : v%18=3
    · exact Or.inl ⟨v/18-2,by omega⟩
    right
    by_cases c : v%18=7
    · exact Or.inl ⟨v/18,by omega,by omega⟩
    right
    by_cases d : v%36=9 ∧ v≥117
    · exact Or.inl ⟨v/36-3,by omega⟩
    right
    by_cases f : v%36=27
    · exact Or.inl ⟨v/36-1,by omega⟩
    right
    by_cases g : v%36=13
    · exact Or.inl ⟨v/36-1,by omega⟩
    right
    by_cases h : v%36=31
    · exact Or.inl ⟨v/36-1,by omega⟩
    right
    by_cases j : v%36=15
    · exact Or.inl ⟨v/36-1,by omega⟩
    right
    by_cases l : v%36=33
    · exact Or.inl ⟨v/36-1,by omega⟩
    right
    omega
  rcases cases with ⟨u,rfl⟩|⟨u,rfl⟩|⟨t,ht,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|
    ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|rfl|rfl
  · exact ⟨_,case1 u,by omega⟩
  · exact ⟨_,case3 u,by omega⟩
  · exact ⟨_,attained t ht,by omega⟩
  · exact ⟨_,case9e u,by omega⟩
  · exact ⟨_,case9o u,by omega⟩
  · exact ⟨_,case13e u,by omega⟩
  · exact ⟨_,case13o u,by omega⟩
  · exact ⟨_,case15e u,by omega⟩
  · exact ⟨_,case15o u,by omega⟩
  · exact ⟨_,exception2,by omega⟩
  · exact ⟨_,exception4,by omega⟩

lemma bounded {v : ℕ} (hv : 37 ≤ v) (adm : admissible v) :
    BddAbove (feasible v) := by
  refine ⟨(5*v+19)/18,?_⟩
  rintro k ⟨S,e,g⟩
  exact upper S e hv adm g

theorem bounds (v : ℕ) (hv : 37 ≤ v) (adm : admissible v) :
    Lc v ∈ feasible v ∧ (5*v+19)/18 - 2 ≤ Lc v ∧ Lc v ≤ (5*v+19)/18 := by
  obtain ⟨k,hk,lo⟩ := witnesses hv adm
  have bd := bounded hv adm
  have h : Lc v ∈ feasible v := Nat.sSup_mem ⟨k,hk⟩ bd
  have lk : k ≤ Lc v := le_csSup bd hk
  refine ⟨h,by omega,?_⟩
  obtain ⟨S,e,g⟩ := h
  exact upper S e hv adm g

theorem exact_progression (t : ℕ) (ht : 2 ≤ t) : Lc (18*t+7) = 5*t+3 := by
  have hv : 37 ≤ 18*t+7 := by omega
  have adm : admissible (18*t+7) := by unfold admissible; omega
  obtain ⟨S,h⟩ := attained t ht
  have lo : 5*t+3 ≤ Lc (18*t+7) := le_csSup (bounded hv adm) ⟨S,_,h⟩
  have := (bounds _ hv adm).2.2
  omega

/-- Epsilon definition along admissible orders, including both residue classes. -/
theorem full_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ v : ℕ, N ≤ v → admissible v →
      |(Lc v : ℝ) / v - 5 / 18| < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  refine ⟨max 37 m,?_⟩
  intro v hv adm
  have hv' : 37 ≤ v := by omega
  obtain ⟨_,lo,hi⟩ := bounds _ hv' adm
  have l : 5*(v:ℝ) ≤ 18*(Lc v : ℝ)+34 := by
    exact_mod_cast (show 5*v ≤ 18*Lc v+34 by omega)
  have u : 18*(Lc v : ℝ) ≤ 5*(v:ℝ)+19 := by
    exact_mod_cast (show 18*Lc v ≤ 5*v+19 by omega)
  have pos : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have e : (2:ℝ)<(v:ℝ)*ε := (div_lt_iff₀ hε).mp
    (lt_of_lt_of_le hm (by exact_mod_cast (show m≤v by omega)))
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> linarith

#print axioms bounds
#print axioms exact_progression
#print axioms full_limit
end Cyclic

/-! ## Consequences -/

namespace Cyclic

theorem exact_three (t : ℕ) (ht : 2 ≤ t) : Lc (18*t+3) = 5*t+1 := by
  obtain ⟨u,rfl⟩ : ∃ u, t=u+2 := ⟨t-2,by omega⟩
  rw [show 18*(u+2)+3 = 18*u+39 by omega]
  have hv : 37 ≤ 18*u+39 := by omega
  have adm : admissible (18*u+39) := by unfold admissible; omega
  obtain ⟨S,h⟩ := case3 u
  have lo : 5*u+11 ≤ Lc (18*u+39) := le_csSup (bounded hv adm) ⟨S,_,h⟩
  have := (bounds _ hv adm).2.2
  omega

theorem exact_thirteen (t : ℕ) (ht : 2 ≤ t) (odd : t%2=1) :
    Lc (18*t+13) = 5*t+4 := by
  obtain ⟨u,rfl⟩ : ∃ u, t=2*u+3 := ⟨t/2-1,by omega⟩
  rw [show 18*(2*u+3)+13 = 36*u+67 by omega]
  have hv : 37 ≤ 36*u+67 := by omega
  have adm : admissible (36*u+67) := by unfold admissible; omega
  obtain ⟨S,h⟩ := case13o u
  have lo : 10*u+19 ≤ Lc (36*u+67) := le_csSup (bounded hv adm) ⟨S,_,h⟩
  have := (bounds _ hv adm).2.2
  omega

#print axioms exact_three
#print axioms exact_thirteen
end Cyclic
