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
    (lo : k ≤ N+1) (rn : X+L+D+L ≤ 2*s+1) (ds : D+2*L ≤ s+2) :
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

end Cyclic

/-! ## Limit -/

namespace Cyclic

/-- All STS on these positions, with all orderings allowed. -/
def feasible (v : ℕ) : Set ℕ :=
  {k | ∃ (S : STS (Fin v)) (e : Fin v ≃ Fin v), Good S e k}

noncomputable def Lc (v : ℕ) := sSup (feasible v)

def admissible (v : ℕ) : Prop := v%6=1 ∨ v%6=3

lemma bounded {v : ℕ} (hv : 37 ≤ v) (adm : admissible v) :
    BddAbove (feasible v) := by
  refine ⟨(5*v+19)/18,?_⟩
  rintro k ⟨S,e,g⟩
  exact upper S e hv adm g

end Cyclic

/-! ## Developing in one residue class modulo three -/
namespace Cyclic
variable {v k : ℕ}

/-- Start of the shorter arc, reduced modulo three. -/
def tag (p q : Fin v) : ℕ := if steps p q < steps q p then p.val%3 else q.val%3

lemma tag_lt (p q : Fin v) : tag p q < 3 := by unfold tag; split <;> omega

lemma tag_symm (odd : v%2=1) (p q : Fin v) (h : p ≠ q) :
    tag p q = tag q p := by
  have := diff p q h
  unfold tag
  split_ifs <;> omega

abbrev KW := ℕ → ℕ → ℤ

def khit (p q : Fin v) : KW :=
  fun d i => if tag p q = i then hit (dist p q) d else 0

def CP (v k : ℕ) (F : KW → ℤ) : Prop :=
  ∃ S : Set (Set (Fin v)),
    (∀ b ∈ S, ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ b = {x,y,z} ∧
      k ≤ dist x z) ∧
    ∀ p q : Fin v, p ≠ q →
      Counts (F (khit p q)) (fun b => b ∈ S ∧ p ∈ b ∧ q ∈ b)

theorem CP.plus {F G : KW → ℤ} (f : CP v k F) (g : CP v k G) :
    CP v k (fun w => F w + G w) := by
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

theorem CP.forget {F : KW → ℤ} {G : Inventory} (f : CP v k F)
    (h : ∀ w, F w = G (fun i => w i 0 + w i 1 + w i 2)) : Pack v k G := by
  obtain ⟨S,hs,cs⟩ := f
  refine ⟨S,hs,?_⟩
  intro p q hp
  have a := cs p q hp
  have e : (fun i => khit p q i 0 + khit p q i 1 + khit p q i 2) = hit (dist p q) := by
    funext i
    have := tag_lt p q
    have e : tag p q = 0 ∨ tag p q = 1 ∨ tag p q = 2 := by omega
    rcases e with e|e|e <;> simp [khit,e]
  rw [h,e] at a
  exact a

section
variable [NeZero v]

lemma tag_shift (dvd : v%3=0) (a b t : Fin v) :
    tag (t+a) (t+b) = (t.val%3 + tag a b)%3 := by
  have mod3 (x : Fin v) : (t+x).val%3 = (t.val%3 + x.val%3)%3 := by
    rw [Fin.val_add, ← Nat.add_mod]
    by_cases h : t.val+x.val<v
    · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_sub_mod (show v ≤ t.val+x.val by omega), Nat.mod_eq_of_lt (by omega : t.val+x.val-v<v)]
    omega
  simp only [tag,shift]
  split <;> exact mod3 _

lemma cedge (odd : v%2=1) (dvd : v%3=0) (p q a b : Fin v) (hp : p ≠ q)
    (i : ℕ) (hi : i<3) (F : Fin v → Set (Fin v)) :
    Counts (khit p q (dist a b) ((i+tag a b)%3))
      (fun B => ∃ t, t.val%3=i ∧ B=F t ∧ Matches p q a b t) := by
  have match_iff (t) (ht : Matches p q a b t) :
      tag p q = (i+tag a b)%3 ↔ t.val%3=i := by
    have e : tag p q = (t.val%3+tag a b)%3 := by
      rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact tag_shift dvd _ _ _
      · rw [tag_symm odd _ _ hp, tag_shift dvd]
    rw [e]
    omega
  unfold khit
  split
  · rename_i h
    have e : (fun B => ∃ t, t.val%3=i ∧ B=F t ∧ Matches p q a b t) =
        (fun B => ∃ t, B=F t ∧ Matches p q a b t) := by
      funext B
      apply propext
      constructor
      · rintro ⟨t,_,g⟩; exact ⟨t,g⟩
      · rintro ⟨t,g,w⟩; exact ⟨t,(match_iff t w).mp h,g,w⟩
    rw [e]
    exact edge odd p q a b hp F
  · rename_i h
    constructor
    · exact le_rfl
    · omega
    · rintro B ⟨t,ht,_,w⟩
      exact False.elim (h ((match_iff t w).mpr ht))
    · omega
end

set_option maxHeartbeats 1200000 in
theorem CP.row {x y z i j l : ℕ} (odd : v%2=1) (dvd : v%3=0)
    (hx : 0<x ∧ 2*x<v) (hy : 0<y ∧ 2*y<v)
    (az : min (x+y) (v-(x+y)) = z) (hz : k ≤ z)
    (hi : i<3) (hj : (i+x)%3=j) (hl : (if x+y=z then i else (i+x+y)%3)=l) :
    CP v k (fun w => w x i + w y j + w z l) := by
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
  have tab : (i+tag a b)%3=i := by
    simp only [tag,steps_cases,va,vb]
    split_ifs <;> omega
  have tbc : (i+tag b c)%3=j := by
    simp only [tag,steps_cases,vb,vc]
    split_ifs <;> omega
  have tac : (i+tag a c)%3=l := by
    simp only [tag,steps_cases,va,vc]
    split_ifs at hl ⊢ <;> omega
  let F (t : Fin v) : Set (Fin v) := {t+a,t+b,t+c}
  let S := {B | ∃ t : Fin v, t.val%3=i ∧ B=F t}
  refine ⟨S,?_,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    refine ⟨t+a,t+b,t+c,?_,?_,?_,rfl,?_⟩
    · exact fun h => (show a ≠ b by omega) (add_left_cancel h)
    · exact fun h => (show b ≠ c by omega) (add_left_cancel h)
    · exact fun h => (show c ≠ a by omega) (add_left_cancel h)
    · unfold dist; rw [shift]; change k ≤ dist a c; rwa [ac]
  intro p q hp
  have proof := ((cedge odd dvd p q a b hp i hi F).plus
    (cedge odd dvd p q b c hp i hi F)).plus (cedge odd dvd p q a c hp i hi F)
  rw [ab,bc,ac,tab,tbc,tac] at proof
  let W (a b : Fin v) (B : Set (Fin v)) :=
    ∃ t : Fin v, t.val%3=i ∧ B=F t ∧ Matches p q a b t
  have e : (fun B => B ∈ S ∧ p ∈ B ∧ q ∈ B) =
      (fun B => (W a b B ∨ W b c B) ∨ W a c B) := by
    funext B
    apply propext
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hp',hq'⟩
      suffices (Matches p q a b t ∨ Matches p q b c t) ∨ Matches p q a c t by
        rcases this with (h|h)|h
        · exact Or.inl (Or.inl ⟨t,ht,rfl,h⟩)
        · exact Or.inl (Or.inr ⟨t,ht,rfl,h⟩)
        · exact Or.inr ⟨t,ht,rfl,h⟩
      simp only [F,Set.mem_insert_iff,Set.mem_singleton_iff] at hp' hq'
      unfold Matches
      grind
    · rintro ((⟨t,ht,rfl,h⟩|⟨t,ht,rfl,h⟩)|⟨t,ht,rfl,h⟩) <;>
        refine ⟨⟨t,ht,rfl⟩,?_⟩ <;> simp only [F,Set.mem_insert_iff,Set.mem_singleton_iff] <;>
        unfold Matches at h <;> grind
  rw [e]
  exact proof
end Cyclic


namespace Cyclic
open Finset
variable {v k N : ℕ}
set_option maxHeartbeats 4000000

def nearEnd (v N d : ℕ) : Inventory :=
  fun w => R w d + single (d+1) w + R (flat v N w) (2*(d+1))
def nearMid (d N : ℕ) : Inventory := fun w => R w N - R w d - single (d+1) w

theorem near1  (eq : v = 2*(N+2*1)+1) (lo : k ≤ N+1) :
    Pack v k (nearEnd v N 0) := by
  have p0 := Pack.runRows (X := 0) (D := 1) (L := 1) eq lo (by omega) (by omega)
  refine p0.change ?_
  intro w
  unfold nearEnd run single
  rw [RP w 0]
  have h := hook eq (by omega) w
  rw [show 2*1-1 = 1 by omega] at h
  ring_nf at h ⊢
  simp only [P_zero,P_one,R_zero] at *
  linarith only [h]

theorem near2 (u : ℕ) (eq : v = 2*(N+2*(4*u+2))+1) (lo : k ≤ N+1) :
    Pack v k (nearEnd v N (4*u+1)) := by
  have p0 := Pack.runRows (X := (1*u+0)) (D := 0) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := (5*u+2)) (D := 1) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p2 := Pack.runRows (X := 0) (D := (2*u+1)) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p3 := Pack.runRows (X := (4*u+2)) (D := (2*u+2)) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p4 := Pack.runRows (X := (4*u+1)) (D := (2*u+0)) (L := 1) eq lo (by omega) (by omega)
  have p5 := Pack.runRows (X := (3*u+0)) (D := (4*u+2)) (L := 1) eq lo (by omega) (by omega)
  refine ((p0.plus (p1.plus p2)).plus (p3.plus (p4.plus p5))).change ?_
  intro w
  unfold nearEnd run single
  rw [RP w (4*u+1)]
  ring_nf
  simp only [P_zero,P_one,R_zero]
  ring

theorem near3 (u : ℕ) (eq : v = 2*(N+2*(4*u+3))+1) (lo : k ≤ N+1) :
    Pack v k (nearEnd v N (4*u+2)) := by
  have p0 := Pack.runRows (X := (1*u+1)) (D := 1) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := (5*u+5)) (D := 0) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p2 := Pack.runRows (X := 0) (D := (2*u+2)) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p3 := Pack.runRows (X := (4*u+3)) (D := (2*u+1)) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p4 := Pack.runRows (X := (2*u+1)) (D := (2*u+0)) (L := 1) eq lo (by omega) (by omega)
  have p5 := Pack.runRows (X := (1*u+0)) (D := (4*u+3)) (L := 1) eq lo (by omega) (by omega)
  refine ((p0.plus (p1.plus p2)).plus (p3.plus (p4.plus p5))).change ?_
  intro w
  unfold nearEnd run single
  rw [RP w (4*u+2)]
  ring_nf
  simp only [P_zero,P_one,R_zero]
  ring

theorem near4 (u : ℕ) (eq : v = 2*(N+2*(4*u+4))+1) (lo : k ≤ N+1) :
    Pack v k (nearEnd v N (4*u+3)) := by
  have p0 := Pack.runRows (X := (1*u+1)) (D := 1) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := (5*u+5)) (D := 0) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p2 := Pack.runRows (X := 1) (D := (2*u+2)) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p3 := Pack.runRows (X := (4*u+4)) (D := (2*u+1)) (L := (1*u+1)) eq lo (by omega) (by omega)
  have p4 := Pack.runRows (X := (4*u+3)) (D := (4*u+4)) (L := 1) eq lo (by omega) (by omega)
  have p5 := Pack.runRows (X := 0) (D := (2*u+0)) (L := 1) eq lo (by omega) (by omega)
  have p6 := Pack.runRows (X := (3*u+2)) (D := (4*u+2)) (L := 1) eq lo (by omega) (by omega)
  refine ((p0.plus (p1.plus p2)).plus ((p3.plus p4).plus (p5.plus p6))).change ?_
  intro w
  unfold nearEnd run single
  rw [RP w (4*u+3)]
  have h := hook eq (by omega) w
  rw [show 2*(4*u+4)-1 = (8*u+7) by omega] at h
  ring_nf at h ⊢
  simp only [P_zero,P_one,R_zero] at *
  linarith only [h]

theorem near5 (u : ℕ) (eq : v = 2*(N+2*(4*u+5))+1) (lo : k ≤ N+1) :
    Pack v k (nearEnd v N (4*u+4)) := by
  have p0 := Pack.runRows (X := (1*u+2)) (D := 1) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p1 := Pack.runRows (X := (5*u+7)) (D := 2) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p2 := Pack.runRows (X := 0) (D := (2*u+1)) (L := (1*u+2)) eq lo (by omega) (by omega)
  have p3 := Pack.runRows (X := (4*u+5)) (D := (2*u+4)) (L := (1*u+0)) eq lo (by omega) (by omega)
  have p4 := Pack.runRows (X := (2*u+2)) (D := (4*u+5)) (L := 1) eq lo (by omega) (by omega)
  have p5 := Pack.runRows (X := (5*u+5)) (D := 0) (L := 1) eq lo (by omega) (by omega)
  have p6 := Pack.runRows (X := (6*u+7)) (D := (2*u+2)) (L := 1) eq lo (by omega) (by omega)
  refine ((p0.plus (p1.plus p2)).plus ((p3.plus p4).plus (p5.plus p6))).change ?_
  intro w
  unfold nearEnd run single
  rw [RP w (4*u+4)]
  have h := hook eq (by omega) w
  rw [show 2*(4*u+5)-1 = (8*u+9) by omega] at h
  ring_nf at h ⊢
  simp only [P_zero,P_one,R_zero] at *
  linarith only [h]

theorem nearEnding (d : ℕ) (eq : v = 2*(N+2*(d+1))+1) (lo : k ≤ N+1) :
    Pack v k (nearEnd v N d) := by
  have h : d=0 ∨ d=4*((d-1)/4)+1 ∨ d=4*((d-1)/4)+2 ∨ d=4*((d-1)/4)+3 ∨
      d=4*((d-1)/4)+4 := by omega
  rcases h with h|h|h|h|h <;> rw [h] at eq ⊢
  · exact near1 eq lo
  · exact near2 _ eq lo
  · exact near3 _ eq lo
  · exact near4 _ eq lo
  · exact near5 _ eq lo

theorem nearComplete {d N : ℕ} (eq : v = 2*(N+2*(d+1))+1)
    (lo : k ≤ N+1) (mid : Pack v k (nearMid d N)) :
    ∃ S : STS (Fin v), Good S (Equiv.refl _) k := by
  have p := mid.plus (nearEnding _ eq lo)
  apply p.design _ (by omega)
  intro i hi hi'
  unfold nearMid nearEnd
  rw [flat_sum eq]
  have e : R (hit i) (N+2*(d+1))=1 := by
    unfold R hit
    rw [sum_eq_single_of_mem (i-1) (by rw [mem_range]; omega)]
    · rw [if_pos (by omega)]
    · intro j _ hn
      rw [if_neg (by omega)]
  omega
end Cyclic


namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order37plus (u : ℕ) :
    ∃ S : STS (Fin (36*u+37)), Good S (Equiv.refl _) (10*u+11) := by
  apply nearComplete (d := (2*u+0)) (N := (14*u+16)) (by omega) (by omega)
  have odd : (36*u+37)%2=1 := by omega
  have p0 := rising (k := (10*u+11)) (X := (2*u+2)) (Y := (8*u+9)) (L := (1*u+0)) odd (by omega) (by omega)
  have p1 := rising (k := (10*u+11)) (X := (3*u+3)) (Y := (9*u+10)) (L := (1*u+0)) odd (by omega) (by omega)
  have p2 := rising (k := (10*u+11)) (X := (4*u+4)) (Y := (6*u+6)) (L := (1*u+1)) odd (by omega) (by omega)
  have p3 := rising (k := (10*u+11)) (X := (5*u+6)) (Y := (7*u+8)) (L := (1*u+0)) odd (by omega) (by omega)
  have p4 := insertRow (k := (10*u+11)) (x := (2*u+0)) (y := (12*u+13)) (z := (14*u+14)) odd (by omega) (by omega) (by omega) (by omega)
  have p5 := insertRow (k := (10*u+11)) (x := (3*u+2)) (y := (7*u+7)) (z := (10*u+10)) odd (by omega) (by omega) (by omega) (by omega)
  have p6 := insertRow (k := (10*u+11)) (x := (4*u+3)) (y := (8*u+8)) (z := (12*u+12)) odd (by omega) (by omega) (by omega) (by omega)
  have p7 := insertRow (k := (10*u+11)) (x := (5*u+5)) (y := (9*u+9)) (z := (14*u+15)) odd (by omega) (by omega) (by omega) (by omega)
  refine (((p0.plus p1).plus (p2.plus p3)).plus ((p4.plus p5).plus (p6.plus p7))).change ?_
  intro w
  simp only [nearMid,rise,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order55plus (u : ℕ) :
    ∃ S : STS (Fin (36*u+55)), Good S (Equiv.refl _) (10*u+16) := by
  apply nearComplete (d := (2*u+1)) (N := (14*u+23)) (by omega) (by omega)
  have odd : (36*u+55)%2=1 := by omega
  have p0 := rising (k := (10*u+16)) (X := (2*u+3)) (Y := (8*u+12)) (L := (1*u+1)) odd (by omega) (by omega)
  have p1 := rising (k := (10*u+16)) (X := (3*u+5)) (Y := (9*u+14)) (L := (1*u+1)) odd (by omega) (by omega)
  have p2 := rising (k := (10*u+16)) (X := (4*u+7)) (Y := (6*u+9)) (L := (1*u+1)) odd (by omega) (by omega)
  have p3 := rising (k := (10*u+16)) (X := (5*u+9)) (Y := (7*u+11)) (L := (1*u+0)) odd (by omega) (by omega)
  have p4 := insertRow (k := (10*u+16)) (x := (2*u+1)) (y := (12*u+19)) (z := (14*u+21)) odd (by omega) (by omega) (by omega) (by omega)
  have p5 := insertRow (k := (10*u+16)) (x := (3*u+4)) (y := (7*u+10)) (z := (10*u+15)) odd (by omega) (by omega) (by omega) (by omega)
  have p6 := insertRow (k := (10*u+16)) (x := (4*u+6)) (y := (8*u+11)) (z := (12*u+18)) odd (by omega) (by omega) (by omega) (by omega)
  have p7 := insertRow (k := (10*u+16)) (x := (5*u+8)) (y := (9*u+13)) (z := (14*u+22)) odd (by omega) (by omega) (by omega) (by omega)
  refine (((p0.plus p1).plus (p2.plus p3)).plus ((p4.plus p5).plus (p6.plus p7))).change ?_
  intro w
  simp only [nearMid,rise,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order49  :
    ∃ S : STS (Fin 49), Good S (Equiv.refl _) 14 := by
  apply complete (s := 1) (N := 22) (by omega) (by omega) (by omega)
  have odd : 49%2=1 := by omega
  have p0 := insertRow (k := 14) (x := 1) (y := 18) (z := 20) odd (by omega) (by omega) (by omega) (by omega)
  have p1 := insertRow (k := 14) (x := 2) (y := 16) (z := 19) odd (by omega) (by omega) (by omega) (by omega)
  have p2 := insertRow (k := 14) (x := 4) (y := 12) (z := 17) odd (by omega) (by omega) (by omega) (by omega)
  have p3 := insertRow (k := 14) (x := 3) (y := 10) (z := 14) odd (by omega) (by omega) (by omega) (by omega)
  have p4 := insertRow (k := 14) (x := 6) (y := 8) (z := 15) odd (by omega) (by omega) (by omega) (by omega)
  have p5 := insertRow (k := 14) (x := 5) (y := 7) (z := 13) odd (by omega) (by omega) (by omega) (by omega)
  have p6 := insertRow (k := 14) (x := 9) (y := 11) (z := 21) odd (by omega) (by omega) (by omega) (by omega)
  refine ((p0.plus (p1.plus p2)).plus ((p3.plus p4).plus (p5.plus p6))).change ?_
  intro w
  simp only [middle,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order85plus (u : ℕ) :
    ∃ S : STS (Fin (36*u+85)), Good S (Equiv.refl _) (10*u+24) := by
  apply complete (s := (2*u+3)) (N := (14*u+36)) (by omega) (by omega) (by omega)
  have odd : (36*u+85)%2=1 := by omega
  have p0 := rising (k := (10*u+24)) (X := (2*u+5)) (Y := (8*u+19)) (L := (2*u+4)) odd (by omega) (by omega)
  have p1 := rising (k := (10*u+24)) (X := (4*u+10)) (Y := (6*u+15)) (L := (1*u+1)) odd (by omega) (by omega)
  have p2 := rising (k := (10*u+24)) (X := (5*u+13)) (Y := (7*u+18)) (L := (1*u+0)) odd (by omega) (by omega)
  have p3 := insertRow (k := (10*u+24)) (x := (2*u+3)) (y := (12*u+28)) (z := (14*u+32)) odd (by omega) (by omega) (by omega) (by omega)
  have p4 := insertRow (k := (10*u+24)) (x := (2*u+4)) (y := (12*u+30)) (z := (14*u+35)) odd (by omega) (by omega) (by omega) (by omega)
  have p5 := insertRow (k := (10*u+24)) (x := (4*u+9)) (y := (6*u+13)) (z := (10*u+23)) odd (by omega) (by omega) (by omega) (by omega)
  have p6 := insertRow (k := (10*u+24)) (x := (5*u+11)) (y := (5*u+12)) (z := (10*u+24)) odd (by omega) (by omega) (by omega) (by omega)
  have p7 := insertRow (k := (10*u+24)) (x := (6*u+14)) (y := (8*u+18)) (z := (14*u+33)) odd (by omega) (by omega) (by omega) (by omega)
  have p8 := insertRow (k := (10*u+24)) (x := (7*u+16)) (y := (7*u+17)) (z := (14*u+34)) odd (by omega) (by omega) (by omega) (by omega)
  refine (((p0.plus p1).plus (p2.plus p3)).plus ((p4.plus p5).plus (p6.plus (p7.plus p8)))).change ?_
  intro w
  simp only [middle,rise,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order45  :
    ∃ S : STS (Fin 45), Good S (Equiv.refl _) 13 := by
  apply complete (s := 2) (N := 18) (by omega) (by omega) (by omega)
  have odd : 45%2=1 := by omega
  have dvd : 45%3=0 := by omega
  have c0 := CP.row (k := 13) (x := 2+1) (y := 11+1) (z := 14+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := 13) (x := 2+1) (y := 11+1) (z := 14+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := 13) (x := 2+1) (y := 12+1) (z := 15+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := 13) (x := 3+1) (y := 11+1) (z := 15+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := 13) (x := 4+1) (y := 7+1) (z := 12+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := 13) (x := 6+1) (y := 6+1) (z := 13+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := 13) (x := 6+1) (y := 8+1) (z := 15+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c7 := CP.row (k := 13) (x := 7+1) (y := 9+1) (z := 17+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c8 := CP.row (k := 13) (x := 7+1) (y := 9+1) (z := 17+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c9 := CP.row (k := 13) (x := 8+1) (y := 3+1) (z := 12+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c10 := CP.row (k := 13) (x := 8+1) (y := 4+1) (z := 13+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c11 := CP.row (k := 13) (x := 9+1) (y := 4+1) (z := 14+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c12 := CP.row (k := 13) (x := 13+1) (y := 3+1) (z := 17+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack 45 13 (fun w => single 2 w + single 3 w + single 4 w + single 6 w + single 7 w + single 8 w + single 9 w + single 11 w + single 12 w + single 13 w + single 14 w + single 15 w + single 17 w) := by
    refine (((c0.plus (c1.plus c2)).plus (c3.plus (c4.plus c5))).plus ((c6.plus (c7.plus c8)).plus ((c9.plus c10).plus (c11.plus c12)))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := 13) (X := 5) (Y := 10) (L := 1) odd (by omega) (by omega)
  refine (p0.plus p1).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order81  :
    ∃ S : STS (Fin 81), Good S (Equiv.refl _) 23 := by
  apply complete (s := 4) (N := 32) (by omega) (by omega) (by omega)
  have odd : 81%2=1 := by omega
  have dvd : 81%3=0 := by omega
  have c0 := CP.row (k := 23) (x := 7+1) (y := 23+1) (z := 31+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := 23) (x := 7+1) (y := 23+1) (z := 31+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := 23) (x := 15+1) (y := 7+1) (z := 23+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := 23) (x := 15+1) (y := 15+1) (z := 31+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack 81 23 (fun w => single 7 w + single 15 w + single 23 w + single 31 w) := by
    refine ((c0.plus c1).plus (c2.plus c3)).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := 23) (X := 4) (Y := 17) (L := 3) odd (by omega) (by omega)
  have p2 := sloping (k := 23) (X := 8) (Y := 13) (L := 1) odd (by omega) (by omega)
  have p3 := sloping (k := 23) (X := 9) (Y := 14) (L := 4) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus p3)).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order63plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+63)), Good S (Equiv.refl _) (30*u+18) := by
  apply complete (s := (6*u+3)) (N := (42*u+25)) (by omega) (by omega) (by omega)
  have odd : (108*u+63)%2=1 := by omega
  have dvd : (108*u+63)%3=0 := by omega
  have c0 := CP.row (k := (30*u+18)) (x := (9*u+5)+1) (y := (24*u+12)+1) (z := (33*u+18)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+18)) (x := (9*u+5)+1) (y := (24*u+12)+1) (z := (33*u+18)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+18)) (x := (9*u+5)+1) (y := (33*u+18)+1) (z := (42*u+24)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+18)) (x := (24*u+12)+1) (y := (42*u+24)+1) (z := (42*u+24)+1) (i := 2) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+63) (30*u+18) (fun w => single (9*u+5) w + single (24*u+12) w + single (33*u+18) w + single (42*u+24) w) := by
    refine ((c0.plus c1).plus (c2.plus c3)).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+18)) (X := (6*u+3)) (Y := (24*u+14)) (L := (3*u+2)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+18)) (X := (9*u+6)) (Y := (18*u+10)) (L := (3*u+1)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+18)) (X := (12*u+7)) (Y := (18*u+11)) (L := (6*u+3)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus p3)).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order99plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+99)), Good S (Equiv.refl _) (30*u+28) := by
  apply complete (s := (6*u+5)) (N := (42*u+39)) (by omega) (by omega) (by omega)
  have odd : (108*u+99)%2=1 := by omega
  have dvd : (108*u+99)%3=0 := by omega
  have c0 := CP.row (k := (30*u+28)) (x := (6*u+5)+1) (y := (24*u+21)+1) (z := (30*u+27)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+28)) (x := (6*u+5)+1) (y := (36*u+32)+1) (z := (42*u+38)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+28)) (x := (12*u+12)+1) (y := (18*u+14)+1) (z := (30*u+27)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+28)) (x := (12*u+12)+1) (y := (27*u+23)+1) (z := (39*u+36)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+28)) (x := (12*u+12)+1) (y := (27*u+23)+1) (z := (39*u+36)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+28)) (x := (18*u+14)+1) (y := (24*u+22)+1) (z := (42*u+37)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+28)) (x := (18*u+14)+1) (y := (24*u+22)+1) (z := (42*u+37)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c7 := CP.row (k := (30*u+28)) (x := (18*u+15)+1) (y := (18*u+16)+1) (z := (36*u+32)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c8 := CP.row (k := (30*u+28)) (x := (18*u+15)+1) (y := (24*u+22)+1) (z := (42*u+38)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c9 := CP.row (k := (30*u+28)) (x := (18*u+16)+1) (y := (18*u+15)+1) (z := (36*u+32)+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c10 := CP.row (k := (30*u+28)) (x := (18*u+16)+1) (y := (24*u+21)+1) (z := (42*u+38)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c11 := CP.row (k := (30*u+28)) (x := (24*u+21)+1) (y := (6*u+5)+1) (z := (30*u+27)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c12 := CP.row (k := (30*u+28)) (x := (39*u+36)+1) (y := (27*u+23)+1) (z := (42*u+37)+1) (i := 2) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+99) (30*u+28) (fun w => single (6*u+5) w + single (12*u+12) w + single (18*u+14) w + single (18*u+15) w + single (18*u+16) w + single (24*u+21) w + single (24*u+22) w + single (27*u+23) w + single (30*u+27) w + single (36*u+32) w + single (39*u+36) w + single (42*u+37) w + single (42*u+38) w) := by
    refine (((c0.plus (c1.plus c2)).plus (c3.plus (c4.plus c5))).plus ((c6.plus (c7.plus c8)).plus ((c9.plus c10).plus (c11.plus c12)))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+28)) (X := (24*u+23)) (Y := (12*u+14)) (L := (3*u+0)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+28)) (X := (27*u+24)) (Y := (6*u+6)) (L := (3*u+3)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+28)) (X := (18*u+17)) (Y := (6*u+7)) (L := (6*u+4)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus p3)).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order117plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+117)), Good S (Equiv.refl _) (30*u+33) := by
  apply complete (s := (6*u+6)) (N := (42*u+46)) (by omega) (by omega) (by omega)
  have odd : (108*u+117)%2=1 := by omega
  have dvd : (108*u+117)%3=0 := by omega
  have c0 := CP.row (k := (30*u+33)) (x := (9*u+9)+1) (y := (24*u+25)+1) (z := (33*u+35)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+33)) (x := (9*u+9)+1) (y := (24*u+25)+1) (z := (33*u+35)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+33)) (x := (12*u+12)+1) (y := (18*u+19)+1) (z := (30*u+32)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+33)) (x := (12*u+12)+1) (y := (18*u+19)+1) (z := (30*u+32)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+33)) (x := (18*u+19)+1) (y := (24*u+25)+1) (z := (42*u+45)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+33)) (x := (30*u+32)+1) (y := (12*u+12)+1) (z := (42*u+45)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+33)) (x := (33*u+35)+1) (y := (9*u+9)+1) (z := (42*u+45)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+117) (30*u+33) (fun w => single (9*u+9) w + single (12*u+12) w + single (18*u+19) w + single (24*u+25) w + single (30*u+32) w + single (33*u+35) w + single (42*u+45) w) := by
    refine ((c0.plus (c1.plus c2)).plus ((c3.plus c4).plus (c5.plus c6))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+33)) (X := (6*u+6)) (Y := (24*u+27)) (L := (3*u+3)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+33)) (X := (9*u+10)) (Y := (18*u+21)) (L := (3*u+2)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+33)) (X := (12*u+13)) (Y := (18*u+20)) (L := (6*u+6)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus p3)).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order135plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+135)), Good S (Equiv.refl _) (30*u+38) := by
  apply complete (s := (6*u+7)) (N := (42*u+53)) (by omega) (by omega) (by omega)
  have odd : (108*u+135)%2=1 := by omega
  have dvd : (108*u+135)%3=0 := by omega
  have c0 := CP.row (k := (30*u+38)) (x := (9*u+11)+1) (y := (24*u+28)+1) (z := (33*u+40)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+38)) (x := (9*u+11)+1) (y := (24*u+28)+1) (z := (33*u+40)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+38)) (x := (9*u+11)+1) (y := (33*u+40)+1) (z := (42*u+52)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+38)) (x := (24*u+28)+1) (y := (42*u+52)+1) (z := (42*u+52)+1) (i := 1) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+135) (30*u+38) (fun w => single (9*u+11) w + single (24*u+28) w + single (33*u+40) w + single (42*u+52) w) := by
    refine ((c0.plus c1).plus (c2.plus c3)).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+38)) (X := (6*u+7)) (Y := (24*u+30)) (L := (3*u+4)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+38)) (X := (9*u+12)) (Y := (18*u+22)) (L := (3*u+3)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+38)) (X := (12*u+15)) (Y := (18*u+23)) (L := (6*u+7)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus p3)).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order153plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+153)), Good S (Equiv.refl _) (30*u+43) := by
  apply complete (s := (6*u+8)) (N := (42*u+60)) (by omega) (by omega) (by omega)
  have odd : (108*u+153)%2=1 := by omega
  have dvd : (108*u+153)%3=0 := by omega
  have c0 := CP.row (k := (30*u+43)) (x := (6*u+8)+1) (y := (30*u+41)+1) (z := (36*u+50)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+43)) (x := (6*u+8)+1) (y := (30*u+41)+1) (z := (36*u+50)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+43)) (x := (6*u+8)+1) (y := (30*u+42)+1) (z := (36*u+51)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+43)) (x := (9*u+12)+1) (y := (30*u+41)+1) (z := (39*u+54)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+43)) (x := (12*u+16)+1) (y := (18*u+25)+1) (z := (30*u+42)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+43)) (x := (12*u+16)+1) (y := (18*u+25)+1) (z := (30*u+42)+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+43)) (x := (12*u+16)+1) (y := (24*u+33)+1) (z := (36*u+50)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c7 := CP.row (k := (30*u+43)) (x := (15*u+21)+1) (y := (18*u+24)+1) (z := (33*u+46)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c8 := CP.row (k := (30*u+43)) (x := (15*u+21)+1) (y := (24*u+32)+1) (z := (39*u+54)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c9 := CP.row (k := (30*u+43)) (x := (15*u+21)+1) (y := (24*u+32)+1) (z := (39*u+54)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c10 := CP.row (k := (30*u+43)) (x := (18*u+25)+1) (y := (24*u+33)+1) (z := (42*u+59)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c11 := CP.row (k := (30*u+43)) (x := (18*u+26)+1) (y := (18*u+24)+1) (z := (36*u+51)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c12 := CP.row (k := (30*u+43)) (x := (18*u+26)+1) (y := (18*u+24)+1) (z := (36*u+51)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c13 := CP.row (k := (30*u+43)) (x := (18*u+26)+1) (y := (24*u+32)+1) (z := (42*u+59)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c14 := CP.row (k := (30*u+43)) (x := (24*u+33)+1) (y := (9*u+12)+1) (z := (33*u+46)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c15 := CP.row (k := (30*u+43)) (x := (33*u+46)+1) (y := (9*u+12)+1) (z := (42*u+59)+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+153) (30*u+43) (fun w => single (6*u+8) w + single (9*u+12) w + single (12*u+16) w + single (15*u+21) w + single (18*u+24) w + single (18*u+25) w + single (18*u+26) w + single (24*u+32) w + single (24*u+33) w + single (30*u+41) w + single (30*u+42) w + single (33*u+46) w + single (36*u+50) w + single (36*u+51) w + single (39*u+54) w + single (42*u+59) w) := by
    refine ((((c0.plus c1).plus (c2.plus c3)).plus ((c4.plus c5).plus (c6.plus c7))).plus (((c8.plus c9).plus (c10.plus c11)).plus ((c12.plus c13).plus (c14.plus c15)))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+43)) (X := (6*u+9)) (Y := (24*u+35)) (L := (3*u+3)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+43)) (X := (9*u+13)) (Y := (18*u+27)) (L := (3*u+3)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+43)) (X := (12*u+17)) (Y := (24*u+34)) (L := (3*u+4)) odd (by omega) (by omega)
  have p4 := sloping (k := (30*u+43)) (X := (15*u+22)) (Y := (18*u+28)) (L := (3*u+2)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus (p3.plus p4))).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order51plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+51)), Good S (Equiv.refl _) (30*u+15) := by
  apply complete (s := (6*u+2)) (N := (42*u+21)) (by omega) (by omega) (by omega)
  have odd : (108*u+51)%2=1 := by omega
  have dvd : (108*u+51)%3=0 := by omega
  have c0 := CP.row (k := (30*u+15)) (x := (6*u+2)+1) (y := (24*u+11)+1) (z := (30*u+14)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+15)) (x := (6*u+2)+1) (y := (36*u+17)+1) (z := (42*u+20)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+15)) (x := (6*u+2)+1) (y := (36*u+17)+1) (z := (42*u+20)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+15)) (x := (6*u+3)+1) (y := (24*u+10)+1) (z := (30*u+14)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+15)) (x := (6*u+3)+1) (y := (30*u+13)+1) (z := (36*u+17)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+15)) (x := (9*u+4)+1) (y := (24*u+11)+1) (z := (33*u+16)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+15)) (x := (9*u+4)+1) (y := (30*u+13)+1) (z := (39*u+18)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c7 := CP.row (k := (30*u+15)) (x := (9*u+4)+1) (y := (30*u+13)+1) (z := (39*u+18)+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c8 := CP.row (k := (30*u+15)) (x := (12*u+5)+1) (y := (18*u+8)+1) (z := (30*u+14)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c9 := CP.row (k := (30*u+15)) (x := (12*u+5)+1) (y := (18*u+9)+1) (z := (30*u+15)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c10 := CP.row (k := (30*u+15)) (x := (12*u+5)+1) (y := (18*u+9)+1) (z := (30*u+15)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c11 := CP.row (k := (30*u+15)) (x := (15*u+7)+1) (y := (24*u+10)+1) (z := (39*u+18)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c12 := CP.row (k := (30*u+15)) (x := (18*u+8)+1) (y := (15*u+7)+1) (z := (33*u+16)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c13 := CP.row (k := (30*u+15)) (x := (18*u+8)+1) (y := (15*u+7)+1) (z := (33*u+16)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c14 := CP.row (k := (30*u+15)) (x := (24*u+10)+1) (y := (18*u+9)+1) (z := (42*u+20)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c15 := CP.row (k := (30*u+15)) (x := (24*u+11)+1) (y := (6*u+3)+1) (z := (30*u+15)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+51) (30*u+15) (fun w => single (6*u+2) w + single (6*u+3) w + single (9*u+4) w + single (12*u+5) w + single (15*u+7) w + single (18*u+8) w + single (18*u+9) w + single (24*u+10) w + single (24*u+11) w + single (30*u+13) w + single (30*u+14) w + single (30*u+15) w + single (33*u+16) w + single (36*u+17) w + single (39*u+18) w + single (42*u+20) w) := by
    refine ((((c0.plus c1).plus (c2.plus c3)).plus ((c4.plus c5).plus (c6.plus c7))).plus (((c8.plus c9).plus (c10.plus c11)).plus ((c12.plus c13).plus (c14.plus c15)))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+15)) (X := (6*u+4)) (Y := (24*u+13)) (L := (3*u+0)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+15)) (X := (9*u+5)) (Y := (18*u+11)) (L := (3*u+0)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+15)) (X := (12*u+6)) (Y := (24*u+12)) (L := (3*u+1)) odd (by omega) (by omega)
  have p4 := sloping (k := (30*u+15)) (X := (15*u+8)) (Y := (18*u+10)) (L := (3*u+0)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus (p3.plus p4))).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order69plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+69)), Good S (Equiv.refl _) (30*u+20) := by
  apply complete (s := (6*u+3)) (N := (42*u+28)) (by omega) (by omega) (by omega)
  have odd : (108*u+69)%2=1 := by omega
  have dvd : (108*u+69)%3=0 := by omega
  have c0 := CP.row (k := (30*u+20)) (x := (6*u+3)+1) (y := (24*u+15)+1) (z := (30*u+19)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+20)) (x := (6*u+4)+1) (y := (24*u+14)+1) (z := (30*u+19)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+20)) (x := (6*u+4)+1) (y := (24*u+14)+1) (z := (30*u+19)+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+20)) (x := (6*u+4)+1) (y := (30*u+18)+1) (z := (36*u+23)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+20)) (x := (9*u+6)+1) (y := (24*u+14)+1) (z := (33*u+21)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+20)) (x := (9*u+6)+1) (y := (30*u+18)+1) (z := (39*u+25)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+20)) (x := (9*u+6)+1) (y := (30*u+18)+1) (z := (39*u+25)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c7 := CP.row (k := (30*u+20)) (x := (15*u+9)+1) (y := (18*u+11)+1) (z := (33*u+21)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c8 := CP.row (k := (30*u+20)) (x := (15*u+9)+1) (y := (24*u+15)+1) (z := (39*u+25)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c9 := CP.row (k := (30*u+20)) (x := (18*u+11)+1) (y := (15*u+9)+1) (z := (33*u+21)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c10 := CP.row (k := (30*u+20)) (x := (18*u+11)+1) (y := (24*u+15)+1) (z := (42*u+27)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c11 := CP.row (k := (30*u+20)) (x := (36*u+23)+1) (y := (6*u+3)+1) (z := (42*u+27)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c12 := CP.row (k := (30*u+20)) (x := (36*u+23)+1) (y := (6*u+3)+1) (z := (42*u+27)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+69) (30*u+20) (fun w => single (6*u+3) w + single (6*u+4) w + single (9*u+6) w + single (15*u+9) w + single (18*u+11) w + single (24*u+14) w + single (24*u+15) w + single (30*u+18) w + single (30*u+19) w + single (33*u+21) w + single (36*u+23) w + single (39*u+25) w + single (42*u+27) w) := by
    refine (((c0.plus (c1.plus c2)).plus (c3.plus (c4.plus c5))).plus ((c6.plus (c7.plus c8)).plus ((c9.plus c10).plus (c11.plus c12)))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+20)) (X := (6*u+5)) (Y := (24*u+16)) (L := (3*u+1)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+20)) (X := (9*u+7)) (Y := (18*u+12)) (L := (3*u+1)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+20)) (X := (12*u+8)) (Y := (24*u+17)) (L := (3*u+1)) odd (by omega) (by omega)
  have p4 := sloping (k := (30*u+20)) (X := (15*u+10)) (Y := (18*u+13)) (L := (3*u+1)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus (p3.plus p4))).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order87plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+87)), Good S (Equiv.refl _) (30*u+25) := by
  apply complete (s := (6*u+4)) (N := (42*u+35)) (by omega) (by omega) (by omega)
  have odd : (108*u+87)%2=1 := by omega
  have dvd : (108*u+87)%3=0 := by omega
  have c0 := CP.row (k := (30*u+25)) (x := (6*u+4)+1) (y := (24*u+19)+1) (z := (30*u+24)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+25)) (x := (6*u+5)+1) (y := (24*u+18)+1) (z := (30*u+24)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+25)) (x := (6*u+5)+1) (y := (24*u+18)+1) (z := (30*u+24)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+25)) (x := (6*u+5)+1) (y := (30*u+23)+1) (z := (36*u+29)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+25)) (x := (9*u+7)+1) (y := (24*u+19)+1) (z := (33*u+27)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+25)) (x := (9*u+7)+1) (y := (30*u+23)+1) (z := (39*u+31)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+25)) (x := (15*u+12)+1) (y := (18*u+14)+1) (z := (33*u+27)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c7 := CP.row (k := (30*u+25)) (x := (15*u+12)+1) (y := (18*u+14)+1) (z := (33*u+27)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c8 := CP.row (k := (30*u+25)) (x := (15*u+12)+1) (y := (24*u+18)+1) (z := (39*u+31)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c9 := CP.row (k := (30*u+25)) (x := (18*u+14)+1) (y := (24*u+19)+1) (z := (42*u+34)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c10 := CP.row (k := (30*u+25)) (x := (30*u+23)+1) (y := (9*u+7)+1) (z := (39*u+31)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c11 := CP.row (k := (30*u+25)) (x := (36*u+29)+1) (y := (6*u+4)+1) (z := (42*u+34)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c12 := CP.row (k := (30*u+25)) (x := (36*u+29)+1) (y := (6*u+4)+1) (z := (42*u+34)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+87) (30*u+25) (fun w => single (6*u+4) w + single (6*u+5) w + single (9*u+7) w + single (15*u+12) w + single (18*u+14) w + single (24*u+18) w + single (24*u+19) w + single (30*u+23) w + single (30*u+24) w + single (33*u+27) w + single (36*u+29) w + single (39*u+31) w + single (42*u+34) w) := by
    refine (((c0.plus (c1.plus c2)).plus (c3.plus (c4.plus c5))).plus ((c6.plus (c7.plus c8)).plus ((c9.plus c10).plus (c11.plus c12)))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+25)) (X := (6*u+6)) (Y := (24*u+21)) (L := (3*u+1)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+25)) (X := (9*u+8)) (Y := (18*u+15)) (L := (3*u+2)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+25)) (X := (12*u+10)) (Y := (24*u+20)) (L := (3*u+2)) odd (by omega) (by omega)
  have p4 := sloping (k := (30*u+25)) (X := (15*u+13)) (Y := (18*u+16)) (L := (3*u+1)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus (p3.plus p4))).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order105plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+105)), Good S (Equiv.refl _) (30*u+30) := by
  apply complete (s := (6*u+5)) (N := (42*u+42)) (by omega) (by omega) (by omega)
  have odd : (108*u+105)%2=1 := by omega
  have dvd : (108*u+105)%3=0 := by omega
  have c0 := CP.row (k := (30*u+30)) (x := (6*u+5)+1) (y := (24*u+23)+1) (z := (30*u+29)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+30)) (x := (6*u+5)+1) (y := (36*u+35)+1) (z := (42*u+41)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+30)) (x := (6*u+5)+1) (y := (36*u+35)+1) (z := (42*u+41)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+30)) (x := (6*u+6)+1) (y := (24*u+22)+1) (z := (30*u+29)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+30)) (x := (6*u+6)+1) (y := (24*u+23)+1) (z := (30*u+30)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+30)) (x := (9*u+9)+1) (y := (24*u+22)+1) (z := (33*u+32)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+30)) (x := (9*u+9)+1) (y := (30*u+28)+1) (z := (39*u+38)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c7 := CP.row (k := (30*u+30)) (x := (9*u+9)+1) (y := (30*u+28)+1) (z := (39*u+38)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c8 := CP.row (k := (30*u+30)) (x := (12*u+11)+1) (y := (18*u+17)+1) (z := (30*u+29)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c9 := CP.row (k := (30*u+30)) (x := (12*u+11)+1) (y := (18*u+18)+1) (z := (30*u+30)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c10 := CP.row (k := (30*u+30)) (x := (15*u+14)+1) (y := (18*u+17)+1) (z := (33*u+32)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c11 := CP.row (k := (30*u+30)) (x := (15*u+14)+1) (y := (18*u+17)+1) (z := (33*u+32)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c12 := CP.row (k := (30*u+30)) (x := (15*u+14)+1) (y := (24*u+23)+1) (z := (39*u+38)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c13 := CP.row (k := (30*u+30)) (x := (18*u+18)+1) (y := (12*u+11)+1) (z := (30*u+30)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c14 := CP.row (k := (30*u+30)) (x := (18*u+18)+1) (y := (24*u+22)+1) (z := (42*u+41)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c15 := CP.row (k := (30*u+30)) (x := (30*u+28)+1) (y := (6*u+6)+1) (z := (36*u+35)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+105) (30*u+30) (fun w => single (6*u+5) w + single (6*u+6) w + single (9*u+9) w + single (12*u+11) w + single (15*u+14) w + single (18*u+17) w + single (18*u+18) w + single (24*u+22) w + single (24*u+23) w + single (30*u+28) w + single (30*u+29) w + single (30*u+30) w + single (33*u+32) w + single (36*u+35) w + single (39*u+38) w + single (42*u+41) w) := by
    refine ((((c0.plus c1).plus (c2.plus c3)).plus ((c4.plus c5).plus (c6.plus c7))).plus (((c8.plus c9).plus (c10.plus c11)).plus ((c12.plus c13).plus (c14.plus c15)))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+30)) (X := (6*u+7)) (Y := (24*u+24)) (L := (3*u+2)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+30)) (X := (9*u+10)) (Y := (18*u+20)) (L := (3*u+1)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+30)) (X := (12*u+12)) (Y := (24*u+25)) (L := (3*u+2)) odd (by omega) (by omega)
  have p4 := sloping (k := (30*u+30)) (X := (15*u+15)) (Y := (18*u+19)) (L := (3*u+2)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus (p3.plus p4))).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order123plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+123)), Good S (Equiv.refl _) (30*u+35) := by
  apply complete (s := (6*u+6)) (N := (42*u+49)) (by omega) (by omega) (by omega)
  have odd : (108*u+123)%2=1 := by omega
  have dvd : (108*u+123)%3=0 := by omega
  have c0 := CP.row (k := (30*u+35)) (x := (6*u+6)+1) (y := (36*u+41)+1) (z := (42*u+48)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+35)) (x := (6*u+6)+1) (y := (36*u+41)+1) (z := (42*u+48)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+35)) (x := (6*u+7)+1) (y := (24*u+26)+1) (z := (30*u+34)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+35)) (x := (6*u+7)+1) (y := (24*u+26)+1) (z := (30*u+34)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+35)) (x := (15*u+17)+1) (y := (18*u+20)+1) (z := (33*u+38)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+35)) (x := (15*u+17)+1) (y := (18*u+20)+1) (z := (33*u+38)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+35)) (x := (15*u+17)+1) (y := (24*u+26)+1) (z := (39*u+44)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c7 := CP.row (k := (30*u+35)) (x := (24*u+27)+1) (y := (6*u+6)+1) (z := (30*u+34)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c8 := CP.row (k := (30*u+35)) (x := (24*u+27)+1) (y := (9*u+10)+1) (z := (33*u+38)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c9 := CP.row (k := (30*u+35)) (x := (24*u+27)+1) (y := (18*u+20)+1) (z := (42*u+48)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c10 := CP.row (k := (30*u+35)) (x := (30*u+33)+1) (y := (6*u+7)+1) (z := (36*u+41)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c11 := CP.row (k := (30*u+35)) (x := (30*u+33)+1) (y := (9*u+10)+1) (z := (39*u+44)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c12 := CP.row (k := (30*u+35)) (x := (30*u+33)+1) (y := (9*u+10)+1) (z := (39*u+44)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+123) (30*u+35) (fun w => single (6*u+6) w + single (6*u+7) w + single (9*u+10) w + single (15*u+17) w + single (18*u+20) w + single (24*u+26) w + single (24*u+27) w + single (30*u+33) w + single (30*u+34) w + single (33*u+38) w + single (36*u+41) w + single (39*u+44) w + single (42*u+48) w) := by
    refine (((c0.plus (c1.plus c2)).plus (c3.plus (c4.plus c5))).plus ((c6.plus (c7.plus c8)).plus ((c9.plus c10).plus (c11.plus c12)))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+35)) (X := (6*u+8)) (Y := (24*u+29)) (L := (3*u+2)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+35)) (X := (9*u+11)) (Y := (18*u+21)) (L := (3*u+3)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+35)) (X := (12*u+14)) (Y := (24*u+28)) (L := (3*u+3)) odd (by omega) (by omega)
  have p4 := sloping (k := (30*u+35)) (X := (15*u+18)) (Y := (18*u+22)) (L := (3*u+2)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus (p3.plus p4))).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order141plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+141)), Good S (Equiv.refl _) (30*u+40) := by
  apply complete (s := (6*u+7)) (N := (42*u+56)) (by omega) (by omega) (by omega)
  have odd : (108*u+141)%2=1 := by omega
  have dvd : (108*u+141)%3=0 := by omega
  have c0 := CP.row (k := (30*u+40)) (x := (6*u+7)+1) (y := (36*u+47)+1) (z := (42*u+55)+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+40)) (x := (6*u+8)+1) (y := (24*u+30)+1) (z := (30*u+39)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+40)) (x := (6*u+8)+1) (y := (24*u+30)+1) (z := (30*u+39)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+40)) (x := (6*u+8)+1) (y := (30*u+38)+1) (z := (36*u+47)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+40)) (x := (9*u+12)+1) (y := (24*u+30)+1) (z := (33*u+43)+1) (i := 1) (j := 2) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+40)) (x := (9*u+12)+1) (y := (30*u+38)+1) (z := (39*u+51)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+40)) (x := (9*u+12)+1) (y := (30*u+38)+1) (z := (39*u+51)+1) (i := 2) (j := 0) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c7 := CP.row (k := (30*u+40)) (x := (15*u+19)+1) (y := (18*u+23)+1) (z := (33*u+43)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c8 := CP.row (k := (30*u+40)) (x := (15*u+19)+1) (y := (18*u+23)+1) (z := (33*u+43)+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c9 := CP.row (k := (30*u+40)) (x := (15*u+19)+1) (y := (24*u+31)+1) (z := (39*u+51)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c10 := CP.row (k := (30*u+40)) (x := (24*u+31)+1) (y := (6*u+7)+1) (z := (30*u+39)+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c11 := CP.row (k := (30*u+40)) (x := (24*u+31)+1) (y := (18*u+23)+1) (z := (42*u+55)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c12 := CP.row (k := (30*u+40)) (x := (36*u+47)+1) (y := (6*u+7)+1) (z := (42*u+55)+1) (i := 0) (j := 0) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+141) (30*u+40) (fun w => single (6*u+7) w + single (6*u+8) w + single (9*u+12) w + single (15*u+19) w + single (18*u+23) w + single (24*u+30) w + single (24*u+31) w + single (30*u+38) w + single (30*u+39) w + single (33*u+43) w + single (36*u+47) w + single (39*u+51) w + single (42*u+55) w) := by
    refine (((c0.plus (c1.plus c2)).plus (c3.plus (c4.plus c5))).plus ((c6.plus (c7.plus c8)).plus ((c9.plus c10).plus (c11.plus c12)))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+40)) (X := (6*u+9)) (Y := (24*u+32)) (L := (3*u+3)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+40)) (X := (9*u+13)) (Y := (18*u+24)) (L := (3*u+3)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+40)) (X := (12*u+16)) (Y := (24*u+33)) (L := (3*u+3)) odd (by omega) (by omega)
  have p4 := sloping (k := (30*u+40)) (X := (15*u+20)) (Y := (18*u+25)) (L := (3*u+3)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus (p3.plus p4))).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem order189plus (u : ℕ) :
    ∃ S : STS (Fin (108*u+189)), Good S (Equiv.refl _) (30*u+53) := by
  apply complete (s := (6*u+10)) (N := (42*u+74)) (by omega) (by omega) (by omega)
  have odd : (108*u+189)%2=1 := by omega
  have dvd : (108*u+189)%3=0 := by omega
  have c0 := CP.row (k := (30*u+53)) (x := (9*u+16)+1) (y := (24*u+39)+1) (z := (33*u+56)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c1 := CP.row (k := (30*u+53)) (x := (9*u+16)+1) (y := (24*u+39)+1) (z := (33*u+56)+1) (i := 1) (j := 0) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c2 := CP.row (k := (30*u+53)) (x := (12*u+19)+1) (y := (18*u+33)+1) (z := (30*u+53)+1) (i := 0) (j := 2) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c3 := CP.row (k := (30*u+53)) (x := (12*u+19)+1) (y := (18*u+33)+1) (z := (30*u+53)+1) (i := 2) (j := 1) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c4 := CP.row (k := (30*u+53)) (x := (18*u+33)+1) (y := (24*u+39)+1) (z := (42*u+73)+1) (i := 0) (j := 1) (l := 0) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c5 := CP.row (k := (30*u+53)) (x := (30*u+53)+1) (y := (12*u+19)+1) (z := (42*u+73)+1) (i := 1) (j := 1) (l := 1) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have c6 := CP.row (k := (30*u+53)) (x := (33*u+56)+1) (y := (9*u+16)+1) (z := (42*u+73)+1) (i := 2) (j := 2) (l := 2) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)
  have col : Pack (108*u+189) (30*u+53) (fun w => single (9*u+16) w + single (12*u+19) w + single (18*u+33) w + single (24*u+39) w + single (30*u+53) w + single (33*u+56) w + single (42*u+73) w) := by
    refine ((c0.plus (c1.plus c2)).plus ((c3.plus c4).plus (c5.plus c6))).forget ?_
    intro w
    simp only [single_eq]
    ac_rfl
  have p0 := col
  have p1 := sloping (k := (30*u+53)) (X := (6*u+10)) (Y := (24*u+41)) (L := (3*u+6)) odd (by omega) (by omega)
  have p2 := sloping (k := (30*u+53)) (X := (9*u+17)) (Y := (18*u+35)) (L := (3*u+2)) odd (by omega) (by omega)
  have p3 := sloping (k := (30*u+53)) (X := (12*u+20)) (Y := (18*u+31)) (L := 1) odd (by omega) (by omega)
  have p4 := sloping (k := (30*u+53)) (X := (12*u+21)) (Y := (18*u+32)) (L := (6*u+10)) odd (by omega) (by omega)
  refine ((p0.plus p1).plus (p2.plus (p3.plus p4))).change ?_
  intro w
  simp only [middle,slope,single,RP]
  ring_nf
end Cyclic

namespace Cyclic

lemma realizes {v k : ℕ} (g : ∃ S : STS (Fin v), Good S (Equiv.refl _) k)
    (e : (5*v+19)/18 = k) : (5*v+19)/18 ∈ feasible v := by
  obtain ⟨S,g⟩ := g
  rw [e]
  exact ⟨S,_,g⟩

set_option maxHeartbeats 4000000 in
theorem exact_witness (v : ℕ) (hv : 37 ≤ v) (adm : admissible v) :
    (5*v+19)/18 ∈ feasible v := by
  unfold admissible at adm
  by_cases h7 : v%18=7
  · rw [show v = 18*(v/18)+7 by omega]
    exact realizes (attained _ (by omega)) (by omega)
  by_cases h45 : v=45
  · rw [h45]
    exact realizes order45 (by omega)
  by_cases h49 : v=49
  · rw [h49]
    exact realizes order49 (by omega)
  by_cases h81 : v=81
  · rw [h81]
    exact realizes order81 (by omega)
  by_cases h39 : v%18=3
  · rw [show v = 18*(v/18-2)+39 by omega]
    exact realizes (case3 _) (by omega)
  by_cases h37 : v%36=1
  · rw [show v = 36*(v/36-1)+37 by omega]
    exact realizes (order37plus _) (by omega)
  by_cases h55 : v%36=19
  · rw [show v = 36*(v/36-1)+55 by omega]
    exact realizes (order55plus _) (by omega)
  by_cases h67 : v%36=31
  · rw [show v = 36*(v/36-1)+67 by omega]
    exact realizes (case13o _) (by omega)
  by_cases h85 : v%36=13
  · rw [show v = 36*(v/36-2)+85 by omega]
    exact realizes (order85plus _) (by omega)
  by_cases h51 : v%108=51
  · rw [show v = 108*(v/108-0)+51 by omega]
    exact realizes (order51plus _) (by omega)
  by_cases h63 : v%108=63
  · rw [show v = 108*(v/108-0)+63 by omega]
    exact realizes (order63plus _) (by omega)
  by_cases h69 : v%108=69
  · rw [show v = 108*(v/108-0)+69 by omega]
    exact realizes (order69plus _) (by omega)
  by_cases h87 : v%108=87
  · rw [show v = 108*(v/108-0)+87 by omega]
    exact realizes (order87plus _) (by omega)
  by_cases h99 : v%108=99
  · rw [show v = 108*(v/108-0)+99 by omega]
    exact realizes (order99plus _) (by omega)
  by_cases h105 : v%108=105
  · rw [show v = 108*(v/108-0)+105 by omega]
    exact realizes (order105plus _) (by omega)
  by_cases h117 : v%108=9
  · rw [show v = 108*(v/108-1)+117 by omega]
    exact realizes (order117plus _) (by omega)
  by_cases h123 : v%108=15
  · rw [show v = 108*(v/108-1)+123 by omega]
    exact realizes (order123plus _) (by omega)
  by_cases h135 : v%108=27
  · rw [show v = 108*(v/108-1)+135 by omega]
    exact realizes (order135plus _) (by omega)
  by_cases h141 : v%108=33
  · rw [show v = 108*(v/108-1)+141 by omega]
    exact realizes (order141plus _) (by omega)
  by_cases h153 : v%108=45
  · rw [show v = 108*(v/108-1)+153 by omega]
    exact realizes (order153plus _) (by omega)
  by_cases h189 : v%108=81
  · rw [show v = 108*(v/108-1)+189 by omega]
    exact realizes (order189plus _) (by omega)
  omega

/-- The maximum over arbitrary systems and cyclic orders. -/
theorem exact_formula (v : ℕ) (hv : 37 ≤ v) (adm : admissible v) :
    Lc v = (5*v+19)/18 := by
  have g := exact_witness v hv adm
  have h : Lc v ∈ feasible v := Nat.sSup_mem ⟨_,g⟩ (bounded hv adm)
  apply Nat.le_antisymm _ (le_csSup (bounded hv adm) g)
  obtain ⟨S,e,h⟩ := h
  exact upper S e hv adm h

#print axioms upper
#print axioms CP.row
#print axioms exact_witness
#print axioms exact_formula
end Cyclic
